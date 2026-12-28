import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange879J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A7L5EdgeRange879J0Table : List Erdos1011PriceWitness := [
  ⟨879, 1, 4, 2, 44⟩,
  ⟨879, 2, 4, 4, 44⟩,
  ⟨879, 4, 4, 4, 44⟩,
  ⟨879, 5, 4, 4, 70⟩,
  ⟨879, 8, 4, 2, 44⟩,
  ⟨879, 9, 4, 4, 70⟩,
  ⟨879, 10, 4, 4, 70⟩,
  ⟨879, 32, 4, 4, 44⟩,
  ⟨879, 33, 4, 4, 70⟩,
  ⟨879, 34, 4, 6, 70⟩,
  ⟨879, 36, 4, 6, 70⟩,
  ⟨879, 37, 4, 6, 90⟩,
  ⟨879, 40, 4, 4, 70⟩,
  ⟨879, 41, 4, 6, 90⟩,
  ⟨879, 42, 4, 6, 90⟩,
  ⟨879, 64, 4, 4, 44⟩,
  ⟨879, 65, 4, 4, 70⟩,
  ⟨879, 66, 4, 6, 70⟩,
  ⟨879, 68, 4, 6, 70⟩,
  ⟨879, 69, 4, 6, 90⟩,
  ⟨879, 72, 4, 4, 70⟩,
  ⟨879, 73, 4, 6, 90⟩,
  ⟨879, 74, 4, 6, 90⟩,
  ⟨879, 96, 4, 6, 70⟩,
  ⟨879, 97, 4, 6, 90⟩,
  ⟨879, 98, 4, 8, 92⟩,
  ⟨879, 100, 4, 8, 92⟩,
  ⟨879, 101, 4, 8, 106⟩,
  ⟨879, 104, 4, 6, 90⟩,
  ⟨879, 105, 4, 8, 106⟩,
  ⟨879, 106, 4, 8, 106⟩,
  ⟨879, 256, 4, 4, 44⟩,
  ⟨879, 257, 4, 4, 70⟩,
  ⟨879, 258, 4, 6, 70⟩,
  ⟨879, 260, 4, 6, 70⟩,
  ⟨879, 261, 4, 6, 90⟩,
  ⟨879, 264, 4, 4, 70⟩,
  ⟨879, 265, 4, 6, 90⟩,
  ⟨879, 266, 4, 6, 90⟩,
  ⟨879, 288, 4, 6, 70⟩,
  ⟨879, 289, 4, 6, 90⟩,
  ⟨879, 290, 4, 8, 92⟩,
  ⟨879, 292, 4, 8, 92⟩,
  ⟨879, 293, 4, 8, 106⟩,
  ⟨879, 296, 4, 6, 90⟩,
  ⟨879, 297, 4, 8, 106⟩,
  ⟨879, 298, 4, 8, 106⟩,
  ⟨879, 320, 4, 6, 70⟩,
  ⟨879, 321, 4, 6, 90⟩,
  ⟨879, 322, 4, 8, 92⟩,
  ⟨879, 324, 4, 8, 92⟩,
  ⟨879, 325, 4, 8, 106⟩,
  ⟨879, 328, 4, 6, 90⟩,
  ⟨879, 329, 4, 8, 106⟩,
  ⟨879, 330, 4, 8, 106⟩,
  ⟨879, 352, 4, 8, 92⟩,
  ⟨879, 353, 3, 9, 106⟩,
  ⟨879, 354, 3, 10, 105⟩,
  ⟨879, 356, 3, 10, 105⟩,
  ⟨879, 357, 3, 10, 114⟩,
  ⟨879, 360, 3, 9, 106⟩,
  ⟨879, 361, 3, 10, 117⟩,
  ⟨879, 362, 3, 10, 114⟩,
  ⟨879, 512, 4, 4, 44⟩,
  ⟨879, 513, 4, 4, 70⟩,
  ⟨879, 514, 4, 6, 70⟩,
  ⟨879, 516, 4, 6, 70⟩,
  ⟨879, 517, 4, 6, 90⟩,
  ⟨879, 520, 4, 4, 70⟩,
  ⟨879, 521, 4, 6, 90⟩,
  ⟨879, 522, 4, 6, 90⟩,
  ⟨879, 544, 4, 6, 70⟩,
  ⟨879, 545, 4, 6, 90⟩,
  ⟨879, 546, 4, 8, 92⟩,
  ⟨879, 548, 4, 8, 92⟩,
  ⟨879, 549, 4, 8, 106⟩,
  ⟨879, 552, 4, 6, 90⟩,
  ⟨879, 553, 4, 8, 106⟩,
  ⟨879, 554, 4, 8, 106⟩,
  ⟨879, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange879J0Keys : erdos1011PriceS10A7L5EdgeRange879J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange879J0Domain 879 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange879J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange879J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange879J0 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 880) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange879J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange879J0Keys erdos1011PriceS10A7L5EdgeRange879J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange879J0
