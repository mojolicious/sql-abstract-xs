use strict;
use warnings;
use Test::More;

# Every statement of the corpus, with every set of options, has to be byte-identical to what SQL::Abstract::Pg
# generates, or be rejected by both. The exceptions are marked in xt/corpus.pl.
plan skip_all => 'SQL::Abstract::Pg required' unless eval 'use SQL::Abstract::Pg; 1';

use FindBin;
use SQL::Abstract::XS;

my $corpus = do "$FindBin::Bin/corpus.pl" or die $@ || $!;

$SIG{__WARN__} = sub { };
my (%rejected, %tagged);
for my $set (@{$corpus->{sets}}) {
  my $name
    = '(' . join(', ', map { ref $_ eq 'ARRAY' ? "[@$_]" : ref $_ ? '{' . join(', ', %$_) . '}' : $_ } @$set) . ')';
  my %set = ref $set->[0] ? %{$set->[0]} : @$set;
  my ($pg, $xs) = (SQL::Abstract::Pg->new(@$set), SQL::Abstract::XS->new(@$set));
  my $failed = 0;

  # Known SQL::Abstract bug: without name_sep it still splits names on "." and joins the quoted parts with nothing
  my $no_sep = !$set{name_sep} && $set{quote_char};

  for my $section (@{(do "$FindBin::Bin/corpus.pl")->{sections}}) {
    for my $case (@{$section->[1]}) {
      my ($code, $tag) = @$case{qw(code tag)};
      $tagged{$code} = $tag if $tag;
      for my $context ('list', 'scalar') {
        my @want     = eval($context eq 'list' ? "\$pg->$code" : "scalar \$pg->$code");
        my $pg_error = $@;
        my @got      = eval($context eq 'list' ? "\$xs->$code" : "scalar \$xs->$code");
        my $xs_error = $@;
        die "$code: $xs_error" if $xs_error =~ /^syntax error|Global symbol/;

        if ($xs_error) {
          $rejected{$code}++;
          next if $pg_error || $tag eq 'strict';
          $failed++;
          fail "$name $code";
          diag "rejected only by SQL::Abstract::XS: $xs_error\nSQL::Abstract::Pg: $want[0]";
          next;
        }
        next if $tag eq 'fixed' || ($no_sep && $code =~ /\./);
        next if is_deeply \@got, \@want, "$name $code ($context)";
        $failed++;
        diag "SQL::Abstract::Pg died: $pg_error" if $pg_error;
      }
    }
  }
  pass "$name" unless $failed;
}

# Marks that no longer mark anything
ok $rejected{$_}, "strict and rejected: $_" for grep { $tagged{$_} eq 'strict' } sort keys %tagged;

done_testing;
