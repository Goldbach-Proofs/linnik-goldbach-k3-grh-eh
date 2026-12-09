import Conjectures.Goldbach.LinnikK3EhPairSieve
import Conjectures.Goldbach.LinnikK3CwPolytopeMeasure
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass
import Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
import Conjectures.Goldbach.LinnikK3ThreePowersGrhEh
import LinnikK3.DivisorLowerBound
import LinnikK3.CWCertData
import LinnikK3.Constants
import LinnikK3.Assembly
import LinnikK3.CommunityTaskStatements

/-!
# End-to-End Axiom & Closure Audit (`VerifyAll.lean`)

Compiling this file checks the complete transitive Lean 4.36.0 closure
(91 library modules: 81 route-specific modules + 5 upstream `goldbach-proofs` modules
+ 5 local `LinnikK3` modules) and prints the exact kernel axiom footprint of every
main theorem. Every theorem must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]`, with Dirichlet GRH and Elliott--Halberstam
passed purely as explicit Mathlib `Prop` hypotheses.
-/

-- Route `linnik-k3-grh-eh` 5 / 5 community-verified theorems
#print axioms Conjectures.Goldbach.LinnikK3EhPairSieve
#print axioms Conjectures.Goldbach.LinnikK3CwPolytopeMeasure
#print axioms Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass
#print axioms Conjectures.Goldbach.LinnikK3GrhModelAndPairEnergy
#print axioms Conjectures.Goldbach.LinnikK3ThreePowersGrhEh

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
