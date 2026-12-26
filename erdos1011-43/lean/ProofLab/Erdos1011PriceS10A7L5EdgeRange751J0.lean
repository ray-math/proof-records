import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange751J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A7L5EdgeRange751J0Table : List Erdos1011PriceWitness := [
  ⟨751, 1, 4, 2, 44⟩,
  ⟨751, 2, 4, 4, 44⟩,
  ⟨751, 4, 4, 4, 44⟩,
  ⟨751, 5, 4, 4, 70⟩,
  ⟨751, 8, 4, 2, 44⟩,
  ⟨751, 9, 4, 4, 70⟩,
  ⟨751, 10, 4, 4, 70⟩,
  ⟨751, 32, 4, 4, 44⟩,
  ⟨751, 33, 4, 4, 70⟩,
  ⟨751, 34, 4, 6, 70⟩,
  ⟨751, 36, 4, 6, 70⟩,
  ⟨751, 37, 4, 6, 90⟩,
  ⟨751, 40, 4, 4, 70⟩,
  ⟨751, 41, 4, 6, 90⟩,
  ⟨751, 42, 4, 6, 90⟩,
  ⟨751, 64, 4, 4, 44⟩,
  ⟨751, 65, 4, 4, 70⟩,
  ⟨751, 66, 4, 6, 70⟩,
  ⟨751, 68, 4, 6, 70⟩,
  ⟨751, 69, 4, 6, 90⟩,
  ⟨751, 72, 4, 4, 70⟩,
  ⟨751, 73, 4, 6, 90⟩,
  ⟨751, 74, 4, 6, 90⟩,
  ⟨751, 96, 4, 6, 70⟩,
  ⟨751, 97, 4, 6, 90⟩,
  ⟨751, 98, 4, 8, 92⟩,
  ⟨751, 100, 4, 8, 92⟩,
  ⟨751, 101, 4, 8, 106⟩,
  ⟨751, 104, 4, 6, 90⟩,
  ⟨751, 105, 4, 8, 106⟩,
  ⟨751, 106, 4, 8, 106⟩,
  ⟨751, 128, 4, 4, 44⟩,
  ⟨751, 129, 4, 4, 70⟩,
  ⟨751, 130, 4, 6, 70⟩,
  ⟨751, 132, 4, 6, 70⟩,
  ⟨751, 133, 4, 6, 90⟩,
  ⟨751, 136, 4, 4, 70⟩,
  ⟨751, 137, 4, 6, 90⟩,
  ⟨751, 138, 4, 6, 90⟩,
  ⟨751, 160, 4, 6, 70⟩,
  ⟨751, 161, 4, 6, 90⟩,
  ⟨751, 162, 4, 8, 92⟩,
  ⟨751, 164, 4, 8, 92⟩,
  ⟨751, 165, 4, 8, 106⟩,
  ⟨751, 168, 4, 6, 90⟩,
  ⟨751, 169, 4, 8, 106⟩,
  ⟨751, 170, 4, 8, 106⟩,
  ⟨751, 192, 4, 6, 70⟩,
  ⟨751, 193, 4, 6, 90⟩,
  ⟨751, 194, 4, 8, 92⟩,
  ⟨751, 196, 4, 8, 92⟩,
  ⟨751, 197, 4, 8, 106⟩,
  ⟨751, 200, 4, 6, 90⟩,
  ⟨751, 201, 4, 8, 106⟩,
  ⟨751, 202, 4, 8, 106⟩,
  ⟨751, 224, 4, 8, 92⟩,
  ⟨751, 225, 3, 9, 106⟩,
  ⟨751, 226, 3, 10, 105⟩,
  ⟨751, 228, 3, 10, 105⟩,
  ⟨751, 229, 3, 10, 114⟩,
  ⟨751, 232, 3, 9, 106⟩,
  ⟨751, 233, 3, 10, 117⟩,
  ⟨751, 234, 3, 10, 114⟩,
  ⟨751, 512, 4, 4, 44⟩,
  ⟨751, 513, 4, 4, 70⟩,
  ⟨751, 514, 4, 6, 70⟩,
  ⟨751, 516, 4, 6, 70⟩,
  ⟨751, 517, 4, 6, 90⟩,
  ⟨751, 520, 4, 4, 70⟩,
  ⟨751, 521, 4, 6, 90⟩,
  ⟨751, 522, 4, 6, 90⟩,
  ⟨751, 544, 4, 6, 70⟩,
  ⟨751, 545, 4, 6, 90⟩,
  ⟨751, 546, 4, 8, 92⟩,
  ⟨751, 548, 4, 8, 92⟩,
  ⟨751, 549, 4, 8, 106⟩,
  ⟨751, 552, 4, 6, 90⟩,
  ⟨751, 553, 4, 8, 106⟩,
  ⟨751, 554, 4, 8, 106⟩,
  ⟨751, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange751J0Keys : erdos1011PriceS10A7L5EdgeRange751J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange751J0Domain 751 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange751J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange751J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange751J0 {R J : Nat}
    (hR : 751 ≤ R ∧ R < 752) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange751J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange751J0Keys erdos1011PriceS10A7L5EdgeRange751J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange751J0
