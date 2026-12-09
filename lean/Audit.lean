import Conjectures.Goldbach.LinnikK3EhPairSieve
import Conjectures.Goldbach.LinnikK3CwPolytopeMeasure
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh
import Conjectures.Goldbach.LinnikK3EhOnly
import LinnikK3.DivisorLowerBound
import LinnikK3.CWCertData
import LinnikK3.Constants
import LinnikK3.Assembly
import LinnikK3.CommunityTaskStatements
import Main

/-!
# Extended axiom audit (`Audit.lean`)

`VerifyAll.lean` audits the self-contained route closure (GRH and Elliott–Halberstam passed as
explicit `Prop` hypotheses). This file additionally audits

* the EH-only corollary `Conjectures.Goldbach.LinnikK3EhOnly`, whose proof discharges the GRH
  hypothesis with `LFunction_eq_zero_re` from the vendored GRH formalization, and
* all five theorems of the vendored GRH formalization (`riemannHypothesis`,
  `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`,
  `LFunction_eq_zero_re_of_isPrimitive`) together with `New.grh`.

Every declaration below must depend only on a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

-- Route `linnik-k3-grh-eh`: 5 / 5 community-verified theorems (GRH and EH as explicit hypotheses)
#check @Conjectures.Goldbach.LinnikK3EhPairSieve
#print axioms Conjectures.Goldbach.LinnikK3EhPairSieve
#check @Conjectures.Goldbach.LinnikK3CwPolytopeMeasure
#print axioms Conjectures.Goldbach.LinnikK3CwPolytopeMeasure
#check @Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass
#print axioms Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass
#check @Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
#print axioms Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
#check @Conjectures.Goldbach.LinnikK3ThreePowersGrhEh
#print axioms Conjectures.Goldbach.LinnikK3ThreePowersGrhEh

-- EH-only corollary (GRH discharged by the vendored formalization)
#check @Conjectures.Goldbach.LinnikK3EhOnly
#print axioms Conjectures.Goldbach.LinnikK3EhOnly

-- Vendored GRH formalization (Levent Alpöge with Claude; readable edition)
#check @riemannHypothesis
#print axioms riemannHypothesis
#check @riemannZeta_eq_zero_re
#print axioms riemannZeta_eq_zero_re
#check @LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_ne_zero_of_half_lt_re
#check @LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re
#check @LFunction_eq_zero_re_of_isPrimitive
#print axioms LFunction_eq_zero_re_of_isPrimitive
#check @New.grh
#print axioms New.grh

-- Local pure-kernel certificates, geometry, and end-to-end assembly
#print axioms LinnikK3.DivisorLowerBound.hit_lower_d1
#print axioms LinnikK3.DivisorLowerBound.hit_lower_d3
#print axioms LinnikK3.DivisorLowerBound.hit_lower_d5
#print axioms LinnikK3.DivisorLowerBound.hit_lower_d7
#print axioms LinnikK3.CWCertData.allWitnesses_valid
#print axioms LinnikK3.Constants.main_floor_gt
#print axioms LinnikK3.Constants.pair_energy_ceil_gt
#print axioms LinnikK3.Constants.net_margin_gt
#print axioms LinnikK3.Constants.regular_polygon_subset_disk
#print axioms LinnikK3.three_powers_assembly
#print axioms LinnikK3.CommunityTasks.closure_target_from_pillars
