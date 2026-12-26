import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange495J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS9A6L5EdgeRange495J0Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 3, 1, 29⟩,
  ⟨495, 2, 3, 3, 30⟩,
  ⟨495, 4, 3, 3, 30⟩,
  ⟨495, 5, 3, 3, 49⟩,
  ⟨495, 8, 3, 1, 29⟩,
  ⟨495, 9, 3, 3, 49⟩,
  ⟨495, 10, 3, 3, 49⟩,
  ⟨495, 32, 3, 3, 30⟩,
  ⟨495, 33, 3, 3, 49⟩,
  ⟨495, 34, 3, 5, 51⟩,
  ⟨495, 36, 3, 5, 51⟩,
  ⟨495, 37, 3, 5, 66⟩,
  ⟨495, 40, 3, 3, 49⟩,
  ⟨495, 41, 3, 5, 66⟩,
  ⟨495, 42, 3, 5, 66⟩,
  ⟨495, 64, 3, 3, 30⟩,
  ⟨495, 65, 3, 3, 49⟩,
  ⟨495, 66, 3, 5, 51⟩,
  ⟨495, 68, 3, 5, 51⟩,
  ⟨495, 69, 3, 5, 66⟩,
  ⟨495, 72, 3, 3, 49⟩,
  ⟨495, 73, 3, 5, 66⟩,
  ⟨495, 74, 3, 5, 66⟩,
  ⟨495, 96, 3, 5, 51⟩,
  ⟨495, 97, 3, 5, 66⟩,
  ⟨495, 98, 2, 8, 68⟩,
  ⟨495, 100, 2, 8, 68⟩,
  ⟨495, 101, 2, 8, 78⟩,
  ⟨495, 104, 3, 5, 66⟩,
  ⟨495, 105, 3, 6, 80⟩,
  ⟨495, 106, 2, 8, 78⟩,
  ⟨495, 128, 3, 3, 30⟩,
  ⟨495, 129, 3, 3, 49⟩,
  ⟨495, 130, 3, 5, 51⟩,
  ⟨495, 132, 3, 5, 51⟩,
  ⟨495, 133, 3, 5, 66⟩,
  ⟨495, 136, 3, 3, 49⟩,
  ⟨495, 137, 3, 5, 66⟩,
  ⟨495, 138, 3, 5, 66⟩,
  ⟨495, 160, 3, 5, 51⟩,
  ⟨495, 161, 3, 5, 66⟩,
  ⟨495, 162, 2, 8, 68⟩,
  ⟨495, 164, 2, 8, 68⟩,
  ⟨495, 165, 2, 8, 78⟩,
  ⟨495, 168, 3, 5, 66⟩,
  ⟨495, 169, 3, 6, 80⟩,
  ⟨495, 170, 2, 8, 78⟩,
  ⟨495, 192, 3, 5, 51⟩,
  ⟨495, 193, 3, 5, 66⟩,
  ⟨495, 194, 2, 8, 68⟩,
  ⟨495, 196, 2, 8, 68⟩,
  ⟨495, 197, 2, 8, 78⟩,
  ⟨495, 200, 3, 5, 66⟩,
  ⟨495, 201, 3, 6, 80⟩,
  ⟨495, 202, 2, 8, 78⟩,
  ⟨495, 224, 2, 8, 64⟩,
  ⟨495, 225, 2, 8, 74⟩,
  ⟨495, 226, 2, 8, 74⟩,
  ⟨495, 228, 2, 8, 74⟩,
  ⟨495, 229, 2, 8, 84⟩,
  ⟨495, 232, 2, 8, 74⟩,
  ⟨495, 233, 2, 8, 84⟩,
  ⟨495, 234, 2, 8, 84⟩,
  ⟨495, 256, 3, 3, 30⟩,
  ⟨495, 257, 3, 3, 49⟩,
  ⟨495, 258, 3, 5, 51⟩,
  ⟨495, 260, 3, 5, 51⟩,
  ⟨495, 261, 3, 5, 66⟩,
  ⟨495, 264, 3, 3, 49⟩,
  ⟨495, 265, 3, 5, 66⟩,
  ⟨495, 266, 3, 5, 66⟩,
  ⟨495, 288, 3, 5, 51⟩,
  ⟨495, 289, 3, 5, 66⟩,
  ⟨495, 290, 2, 8, 68⟩,
  ⟨495, 292, 2, 8, 68⟩,
  ⟨495, 293, 2, 8, 78⟩,
  ⟨495, 296, 3, 5, 66⟩,
  ⟨495, 297, 3, 6, 80⟩,
  ⟨495, 298, 2, 8, 78⟩,
  ⟨495, 320, 3, 5, 51⟩]

theorem erdos1011PriceS9A6L5EdgeRange495J0Keys : erdos1011PriceS9A6L5EdgeRange495J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange495J0Domain 495 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange495J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange495J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange495J0 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange495J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange495J0Keys erdos1011PriceS9A6L5EdgeRange495J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange495J0
