import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range507J0Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 329))
def erdos1011PriceS9A4L5Range507J0Table : List Erdos1011PriceWitness := [
  ⟨507, 1, 3, 3, 30⟩,
  ⟨507, 2, 3, 1, 29⟩,
  ⟨507, 8, 3, 1, 29⟩,
  ⟨507, 9, 3, 3, 49⟩,
  ⟨507, 10, 3, 3, 49⟩,
  ⟨507, 16, 3, 3, 30⟩,
  ⟨507, 18, 3, 3, 49⟩,
  ⟨507, 32, 3, 3, 30⟩,
  ⟨507, 33, 3, 5, 51⟩,
  ⟨507, 34, 3, 3, 49⟩,
  ⟨507, 40, 3, 3, 49⟩,
  ⟨507, 41, 3, 5, 66⟩,
  ⟨507, 42, 3, 5, 66⟩,
  ⟨507, 48, 3, 5, 51⟩,
  ⟨507, 50, 3, 5, 66⟩,
  ⟨507, 64, 3, 3, 30⟩,
  ⟨507, 65, 3, 5, 51⟩,
  ⟨507, 66, 3, 3, 49⟩,
  ⟨507, 72, 3, 3, 49⟩,
  ⟨507, 73, 3, 5, 66⟩,
  ⟨507, 74, 3, 5, 66⟩,
  ⟨507, 80, 3, 5, 51⟩,
  ⟨507, 82, 3, 5, 66⟩,
  ⟨507, 96, 3, 5, 51⟩,
  ⟨507, 97, 2, 6, 64⟩,
  ⟨507, 98, 3, 5, 66⟩,
  ⟨507, 104, 3, 5, 66⟩,
  ⟨507, 105, 2, 6, 74⟩,
  ⟨507, 106, 3, 6, 78⟩,
  ⟨507, 112, 2, 6, 64⟩,
  ⟨507, 114, 2, 6, 74⟩,
  ⟨507, 128, 3, 3, 30⟩,
  ⟨507, 129, 3, 5, 51⟩,
  ⟨507, 130, 3, 3, 49⟩,
  ⟨507, 136, 3, 3, 49⟩,
  ⟨507, 137, 3, 5, 66⟩,
  ⟨507, 138, 3, 5, 66⟩,
  ⟨507, 144, 3, 5, 51⟩,
  ⟨507, 146, 3, 5, 66⟩,
  ⟨507, 160, 3, 5, 51⟩,
  ⟨507, 161, 2, 6, 64⟩,
  ⟨507, 162, 3, 5, 66⟩,
  ⟨507, 168, 3, 5, 66⟩,
  ⟨507, 169, 2, 6, 74⟩,
  ⟨507, 170, 3, 6, 78⟩,
  ⟨507, 176, 2, 6, 64⟩,
  ⟨507, 178, 2, 6, 74⟩,
  ⟨507, 192, 3, 5, 51⟩,
  ⟨507, 193, 2, 6, 64⟩,
  ⟨507, 194, 3, 5, 66⟩,
  ⟨507, 200, 3, 5, 66⟩,
  ⟨507, 201, 2, 6, 74⟩,
  ⟨507, 202, 3, 6, 78⟩,
  ⟨507, 208, 2, 6, 64⟩,
  ⟨507, 210, 2, 6, 74⟩,
  ⟨507, 224, 2, 6, 60⟩,
  ⟨507, 225, 2, 8, 70⟩,
  ⟨507, 226, 2, 6, 70⟩,
  ⟨507, 232, 2, 6, 70⟩,
  ⟨507, 240, 2, 8, 70⟩,
  ⟨507, 256, 3, 3, 30⟩,
  ⟨507, 257, 3, 5, 51⟩,
  ⟨507, 258, 3, 3, 49⟩,
  ⟨507, 264, 3, 3, 49⟩,
  ⟨507, 265, 3, 5, 66⟩,
  ⟨507, 266, 3, 5, 66⟩,
  ⟨507, 272, 3, 5, 51⟩,
  ⟨507, 274, 3, 5, 66⟩,
  ⟨507, 288, 3, 5, 51⟩,
  ⟨507, 289, 2, 6, 64⟩,
  ⟨507, 290, 3, 5, 66⟩,
  ⟨507, 296, 3, 5, 66⟩,
  ⟨507, 297, 2, 6, 74⟩,
  ⟨507, 298, 3, 6, 78⟩,
  ⟨507, 304, 2, 6, 64⟩,
  ⟨507, 306, 2, 6, 74⟩,
  ⟨507, 320, 3, 5, 51⟩,
  ⟨507, 321, 2, 6, 64⟩,
  ⟨507, 322, 3, 5, 66⟩,
  ⟨507, 328, 3, 5, 66⟩]

theorem erdos1011PriceS9A4L5Range507J0Keys : erdos1011PriceS9A4L5Range507J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range507J0Domain 507 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range507J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range507J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range507J0 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hJrange : 0 ≤ J ∧ J < 329)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A4L5Range507J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range507J0Keys erdos1011PriceS9A4L5Range507J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range507J0
