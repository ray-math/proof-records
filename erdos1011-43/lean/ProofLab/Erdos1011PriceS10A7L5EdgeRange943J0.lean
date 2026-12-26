import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange943J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange943J0Table : List Erdos1011PriceWitness := [
  ⟨943, 1, 4, 2, 44⟩,
  ⟨943, 2, 4, 4, 44⟩,
  ⟨943, 4, 4, 4, 44⟩,
  ⟨943, 5, 4, 4, 70⟩,
  ⟨943, 8, 4, 2, 44⟩,
  ⟨943, 9, 4, 4, 70⟩,
  ⟨943, 10, 4, 4, 70⟩,
  ⟨943, 32, 4, 4, 44⟩,
  ⟨943, 33, 4, 4, 70⟩,
  ⟨943, 34, 4, 6, 70⟩,
  ⟨943, 36, 4, 6, 70⟩,
  ⟨943, 37, 4, 6, 90⟩,
  ⟨943, 40, 4, 4, 70⟩,
  ⟨943, 41, 4, 6, 90⟩,
  ⟨943, 42, 4, 6, 90⟩,
  ⟨943, 128, 4, 4, 44⟩,
  ⟨943, 129, 4, 4, 70⟩,
  ⟨943, 130, 4, 6, 70⟩,
  ⟨943, 132, 4, 6, 70⟩,
  ⟨943, 133, 4, 6, 90⟩,
  ⟨943, 136, 4, 4, 70⟩,
  ⟨943, 137, 4, 6, 90⟩,
  ⟨943, 138, 4, 6, 90⟩,
  ⟨943, 160, 4, 6, 70⟩,
  ⟨943, 161, 4, 6, 90⟩,
  ⟨943, 162, 4, 8, 92⟩,
  ⟨943, 164, 4, 8, 92⟩,
  ⟨943, 165, 4, 8, 106⟩,
  ⟨943, 168, 4, 6, 90⟩,
  ⟨943, 169, 4, 8, 106⟩,
  ⟨943, 170, 4, 8, 106⟩,
  ⟨943, 256, 4, 4, 44⟩,
  ⟨943, 257, 4, 4, 70⟩,
  ⟨943, 258, 4, 6, 70⟩,
  ⟨943, 260, 4, 6, 70⟩,
  ⟨943, 261, 4, 6, 90⟩,
  ⟨943, 264, 4, 4, 70⟩,
  ⟨943, 265, 4, 6, 90⟩,
  ⟨943, 266, 4, 6, 90⟩,
  ⟨943, 288, 4, 6, 70⟩,
  ⟨943, 289, 4, 6, 90⟩,
  ⟨943, 290, 4, 8, 92⟩,
  ⟨943, 292, 4, 8, 92⟩,
  ⟨943, 293, 4, 8, 106⟩,
  ⟨943, 296, 4, 6, 90⟩,
  ⟨943, 297, 4, 8, 106⟩,
  ⟨943, 298, 4, 8, 106⟩,
  ⟨943, 384, 4, 6, 70⟩,
  ⟨943, 385, 4, 6, 90⟩,
  ⟨943, 386, 4, 8, 92⟩,
  ⟨943, 388, 4, 8, 92⟩,
  ⟨943, 389, 4, 8, 106⟩,
  ⟨943, 392, 4, 6, 90⟩,
  ⟨943, 393, 4, 8, 106⟩,
  ⟨943, 394, 4, 8, 106⟩,
  ⟨943, 416, 4, 8, 92⟩,
  ⟨943, 417, 3, 9, 106⟩,
  ⟨943, 418, 3, 10, 105⟩,
  ⟨943, 420, 3, 10, 105⟩,
  ⟨943, 421, 3, 10, 114⟩,
  ⟨943, 424, 3, 9, 106⟩,
  ⟨943, 425, 3, 10, 117⟩,
  ⟨943, 426, 3, 10, 114⟩,
  ⟨943, 512, 4, 4, 44⟩,
  ⟨943, 513, 4, 4, 70⟩,
  ⟨943, 514, 4, 6, 70⟩,
  ⟨943, 516, 4, 6, 70⟩,
  ⟨943, 517, 4, 6, 90⟩,
  ⟨943, 520, 4, 4, 70⟩,
  ⟨943, 521, 4, 6, 90⟩,
  ⟨943, 522, 4, 6, 90⟩,
  ⟨943, 544, 4, 6, 70⟩,
  ⟨943, 545, 4, 6, 90⟩,
  ⟨943, 546, 4, 8, 92⟩,
  ⟨943, 548, 4, 8, 92⟩,
  ⟨943, 549, 4, 8, 106⟩,
  ⟨943, 552, 4, 6, 90⟩,
  ⟨943, 553, 4, 8, 106⟩,
  ⟨943, 554, 4, 8, 106⟩,
  ⟨943, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange943J0Keys : erdos1011PriceS10A7L5EdgeRange943J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange943J0Domain 943 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange943J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange943J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange943J0 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange943J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange943J0Keys erdos1011PriceS10A7L5EdgeRange943J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange943J0
