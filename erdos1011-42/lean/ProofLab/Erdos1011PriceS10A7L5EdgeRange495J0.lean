import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange495J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A7L5EdgeRange495J0Table : List Erdos1011PriceWitness := [
  ⟨495, 1, 4, 2, 44⟩,
  ⟨495, 2, 4, 4, 44⟩,
  ⟨495, 4, 4, 4, 44⟩,
  ⟨495, 5, 4, 4, 70⟩,
  ⟨495, 8, 4, 2, 44⟩,
  ⟨495, 9, 4, 4, 70⟩,
  ⟨495, 10, 4, 4, 70⟩,
  ⟨495, 32, 4, 4, 44⟩,
  ⟨495, 33, 4, 4, 70⟩,
  ⟨495, 34, 4, 6, 70⟩,
  ⟨495, 36, 4, 6, 70⟩,
  ⟨495, 37, 4, 6, 90⟩,
  ⟨495, 40, 4, 4, 70⟩,
  ⟨495, 41, 4, 6, 90⟩,
  ⟨495, 42, 4, 6, 90⟩,
  ⟨495, 64, 4, 4, 44⟩,
  ⟨495, 65, 4, 4, 70⟩,
  ⟨495, 66, 4, 6, 70⟩,
  ⟨495, 68, 4, 6, 70⟩,
  ⟨495, 69, 4, 6, 90⟩,
  ⟨495, 72, 4, 4, 70⟩,
  ⟨495, 73, 4, 6, 90⟩,
  ⟨495, 74, 4, 6, 90⟩,
  ⟨495, 96, 4, 6, 70⟩,
  ⟨495, 97, 4, 6, 90⟩,
  ⟨495, 98, 4, 8, 92⟩,
  ⟨495, 100, 4, 8, 92⟩,
  ⟨495, 101, 4, 8, 106⟩,
  ⟨495, 104, 4, 6, 90⟩,
  ⟨495, 105, 4, 8, 106⟩,
  ⟨495, 106, 4, 8, 106⟩,
  ⟨495, 128, 4, 4, 44⟩,
  ⟨495, 129, 4, 4, 70⟩,
  ⟨495, 130, 4, 6, 70⟩,
  ⟨495, 132, 4, 6, 70⟩,
  ⟨495, 133, 4, 6, 90⟩,
  ⟨495, 136, 4, 4, 70⟩,
  ⟨495, 137, 4, 6, 90⟩,
  ⟨495, 138, 4, 6, 90⟩,
  ⟨495, 160, 4, 6, 70⟩,
  ⟨495, 161, 4, 6, 90⟩,
  ⟨495, 162, 4, 8, 92⟩,
  ⟨495, 164, 4, 8, 92⟩,
  ⟨495, 165, 4, 8, 106⟩,
  ⟨495, 168, 4, 6, 90⟩,
  ⟨495, 169, 4, 8, 106⟩,
  ⟨495, 170, 4, 8, 106⟩,
  ⟨495, 192, 4, 6, 70⟩,
  ⟨495, 193, 4, 6, 90⟩,
  ⟨495, 194, 4, 8, 92⟩,
  ⟨495, 196, 4, 8, 92⟩,
  ⟨495, 197, 4, 8, 106⟩,
  ⟨495, 200, 4, 6, 90⟩,
  ⟨495, 201, 4, 8, 106⟩,
  ⟨495, 202, 4, 8, 106⟩,
  ⟨495, 224, 4, 8, 92⟩,
  ⟨495, 225, 3, 9, 106⟩,
  ⟨495, 226, 3, 10, 105⟩,
  ⟨495, 228, 3, 10, 105⟩,
  ⟨495, 229, 3, 10, 114⟩,
  ⟨495, 232, 3, 9, 106⟩,
  ⟨495, 233, 3, 10, 117⟩,
  ⟨495, 234, 3, 10, 114⟩,
  ⟨495, 256, 4, 4, 44⟩,
  ⟨495, 257, 4, 4, 70⟩,
  ⟨495, 258, 4, 6, 70⟩,
  ⟨495, 260, 4, 6, 70⟩,
  ⟨495, 261, 4, 6, 90⟩,
  ⟨495, 264, 4, 4, 70⟩,
  ⟨495, 265, 4, 6, 90⟩,
  ⟨495, 266, 4, 6, 90⟩,
  ⟨495, 288, 4, 6, 70⟩,
  ⟨495, 289, 4, 6, 90⟩,
  ⟨495, 290, 4, 8, 92⟩,
  ⟨495, 292, 4, 8, 92⟩,
  ⟨495, 293, 4, 8, 106⟩,
  ⟨495, 296, 4, 6, 90⟩,
  ⟨495, 297, 4, 8, 106⟩,
  ⟨495, 298, 4, 8, 106⟩,
  ⟨495, 320, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange495J0Keys : erdos1011PriceS10A7L5EdgeRange495J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange495J0Domain 495 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange495J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange495J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange495J0 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange495J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange495J0Keys erdos1011PriceS10A7L5EdgeRange495J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange495J0
