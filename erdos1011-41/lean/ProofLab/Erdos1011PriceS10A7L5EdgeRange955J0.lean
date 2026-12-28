import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange955J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange955J0Table : List Erdos1011PriceWitness := [
  ⟨955, 1, 4, 4, 44⟩,
  ⟨955, 2, 4, 2, 44⟩,
  ⟨955, 8, 4, 2, 44⟩,
  ⟨955, 9, 4, 4, 70⟩,
  ⟨955, 10, 4, 4, 70⟩,
  ⟨955, 16, 4, 4, 44⟩,
  ⟨955, 18, 4, 4, 70⟩,
  ⟨955, 32, 4, 4, 44⟩,
  ⟨955, 33, 4, 6, 70⟩,
  ⟨955, 34, 4, 4, 70⟩,
  ⟨955, 40, 4, 4, 70⟩,
  ⟨955, 41, 4, 6, 90⟩,
  ⟨955, 42, 4, 6, 90⟩,
  ⟨955, 48, 4, 6, 70⟩,
  ⟨955, 50, 4, 6, 90⟩,
  ⟨955, 128, 4, 4, 44⟩,
  ⟨955, 129, 4, 6, 70⟩,
  ⟨955, 130, 4, 4, 70⟩,
  ⟨955, 136, 4, 4, 70⟩,
  ⟨955, 137, 4, 6, 90⟩,
  ⟨955, 138, 4, 6, 90⟩,
  ⟨955, 144, 4, 6, 70⟩,
  ⟨955, 146, 4, 6, 90⟩,
  ⟨955, 160, 4, 6, 70⟩,
  ⟨955, 161, 4, 8, 92⟩,
  ⟨955, 162, 4, 6, 90⟩,
  ⟨955, 168, 4, 6, 90⟩,
  ⟨955, 169, 4, 8, 106⟩,
  ⟨955, 170, 4, 8, 106⟩,
  ⟨955, 176, 4, 8, 92⟩,
  ⟨955, 178, 4, 8, 106⟩,
  ⟨955, 256, 4, 4, 44⟩,
  ⟨955, 257, 4, 6, 70⟩,
  ⟨955, 258, 4, 4, 70⟩,
  ⟨955, 264, 4, 4, 70⟩,
  ⟨955, 265, 4, 6, 90⟩,
  ⟨955, 266, 4, 6, 90⟩,
  ⟨955, 272, 4, 6, 70⟩,
  ⟨955, 274, 4, 6, 90⟩,
  ⟨955, 288, 4, 6, 70⟩,
  ⟨955, 289, 4, 8, 92⟩,
  ⟨955, 290, 4, 6, 90⟩,
  ⟨955, 296, 4, 6, 90⟩,
  ⟨955, 297, 4, 8, 106⟩,
  ⟨955, 298, 4, 8, 106⟩,
  ⟨955, 304, 4, 8, 92⟩,
  ⟨955, 306, 4, 8, 106⟩,
  ⟨955, 384, 4, 6, 70⟩,
  ⟨955, 385, 4, 8, 92⟩,
  ⟨955, 386, 4, 6, 90⟩,
  ⟨955, 392, 4, 6, 90⟩,
  ⟨955, 393, 4, 8, 106⟩,
  ⟨955, 394, 4, 8, 106⟩,
  ⟨955, 400, 4, 8, 92⟩,
  ⟨955, 402, 4, 8, 106⟩,
  ⟨955, 416, 4, 8, 92⟩,
  ⟨955, 417, 3, 10, 105⟩,
  ⟨955, 418, 3, 9, 106⟩,
  ⟨955, 424, 3, 9, 106⟩,
  ⟨955, 425, 3, 10, 114⟩,
  ⟨955, 426, 3, 10, 117⟩,
  ⟨955, 432, 3, 10, 105⟩,
  ⟨955, 434, 3, 10, 114⟩,
  ⟨955, 512, 4, 4, 44⟩,
  ⟨955, 513, 4, 6, 70⟩,
  ⟨955, 514, 4, 4, 70⟩,
  ⟨955, 520, 4, 4, 70⟩,
  ⟨955, 521, 4, 6, 90⟩,
  ⟨955, 522, 4, 6, 90⟩,
  ⟨955, 528, 4, 6, 70⟩,
  ⟨955, 530, 4, 6, 90⟩,
  ⟨955, 544, 4, 6, 70⟩,
  ⟨955, 545, 4, 8, 92⟩,
  ⟨955, 546, 4, 6, 90⟩,
  ⟨955, 552, 4, 6, 90⟩,
  ⟨955, 553, 4, 8, 106⟩,
  ⟨955, 554, 4, 8, 106⟩,
  ⟨955, 560, 4, 8, 92⟩,
  ⟨955, 562, 4, 8, 106⟩,
  ⟨955, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange955J0Keys : erdos1011PriceS10A7L5EdgeRange955J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange955J0Domain 955 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange955J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange955J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange955J0 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange955J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange955J0Keys erdos1011PriceS10A7L5EdgeRange955J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange955J0
