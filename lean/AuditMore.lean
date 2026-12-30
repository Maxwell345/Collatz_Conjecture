import Band
import Peaks
import DirectLimit
import IntervalMoment
import Spacing
import Binary
import Normal

/-!
Optional inspection of the extended proof drafts. These commands have
not been run. Read each type for explicit hypotheses. A hypotheses list
and the global axiom dependencies of a theorem are different things.
-/

open Hailstone

#check paper_eq_five
#check hits_four
#check paper_eq_six
#check paper_lemma_four
#check IntervalMoment.paper_lemma_five
#print Hailstone.Spacing.TwoForms
#check Spacing.lemma_six_of_two_forms
#check Binary.paper_eq_twenty_two
#print Hailstone.OverrunEstimate
#check band_to_seventeen_tenths
#check band_from_overrun
#check paper_eq_fifty_six
#print Hailstone.ReferenceRatio
#print Hailstone.WeightedTransfer
#check poisson_of_inputs
#check poisson_at_L_of_reference
#check all_peak_at_L
#check survivor_peak_of_inputs
#print Hailstone.PgfEnvelope
#check chernoff_of_envelope
#print Hailstone.NormalTaylor
#print Hailstone.NearOneTransfer
#check normal_mgf_of_inputs

#print axioms Hailstone.paper_eq_five
#print axioms Hailstone.paper_eq_six
#print axioms Hailstone.paper_lemma_four
#print axioms Hailstone.IntervalMoment.paper_lemma_five
#print axioms Hailstone.Binary.paper_eq_twenty_two
#print axioms Hailstone.band_to_seventeen_tenths
#print axioms Hailstone.paper_eq_fifty_six
#print axioms Hailstone.all_peak_at_L
