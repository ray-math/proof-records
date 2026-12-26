import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange957J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange957J0Table : List Erdos1011PriceWitness := [
  ⟨957, 1, 4, 2, 44⟩,
  ⟨957, 4, 4, 2, 44⟩,
  ⟨957, 5, 4, 4, 70⟩,
  ⟨957, 8, 4, 4, 44⟩,
  ⟨957, 9, 4, 4, 70⟩,
  ⟨957, 16, 4, 4, 44⟩,
  ⟨957, 20, 4, 4, 70⟩,
  ⟨957, 32, 4, 4, 44⟩,
  ⟨957, 33, 4, 4, 70⟩,
  ⟨957, 36, 4, 4, 70⟩,
  ⟨957, 37, 4, 6, 90⟩,
  ⟨957, 40, 4, 6, 70⟩,
  ⟨957, 41, 4, 6, 90⟩,
  ⟨957, 48, 4, 6, 70⟩,
  ⟨957, 52, 4, 6, 90⟩,
  ⟨957, 128, 4, 4, 44⟩,
  ⟨957, 129, 4, 4, 70⟩,
  ⟨957, 132, 4, 4, 70⟩,
  ⟨957, 133, 4, 6, 90⟩,
  ⟨957, 136, 4, 6, 70⟩,
  ⟨957, 137, 4, 6, 90⟩,
  ⟨957, 144, 4, 6, 70⟩,
  ⟨957, 148, 4, 6, 90⟩,
  ⟨957, 160, 4, 6, 70⟩,
  ⟨957, 161, 4, 6, 90⟩,
  ⟨957, 164, 4, 6, 90⟩,
  ⟨957, 165, 4, 8, 106⟩,
  ⟨957, 168, 4, 8, 92⟩,
  ⟨957, 169, 4, 8, 106⟩,
  ⟨957, 176, 4, 8, 92⟩,
  ⟨957, 180, 4, 8, 106⟩,
  ⟨957, 256, 4, 4, 44⟩,
  ⟨957, 257, 4, 4, 70⟩,
  ⟨957, 260, 4, 4, 70⟩,
  ⟨957, 261, 4, 6, 90⟩,
  ⟨957, 264, 4, 6, 70⟩,
  ⟨957, 265, 4, 6, 90⟩,
  ⟨957, 272, 4, 6, 70⟩,
  ⟨957, 276, 4, 6, 90⟩,
  ⟨957, 288, 4, 6, 70⟩,
  ⟨957, 289, 4, 6, 90⟩,
  ⟨957, 292, 4, 6, 90⟩,
  ⟨957, 293, 4, 8, 106⟩,
  ⟨957, 296, 4, 8, 92⟩,
  ⟨957, 297, 4, 8, 106⟩,
  ⟨957, 304, 4, 8, 92⟩,
  ⟨957, 308, 4, 8, 106⟩,
  ⟨957, 384, 4, 6, 70⟩,
  ⟨957, 385, 4, 6, 90⟩,
  ⟨957, 388, 4, 6, 90⟩,
  ⟨957, 389, 4, 8, 106⟩,
  ⟨957, 392, 4, 8, 92⟩,
  ⟨957, 393, 4, 8, 106⟩,
  ⟨957, 400, 4, 8, 92⟩,
  ⟨957, 404, 4, 8, 106⟩,
  ⟨957, 416, 4, 8, 92⟩,
  ⟨957, 417, 3, 9, 106⟩,
  ⟨957, 420, 3, 9, 106⟩,
  ⟨957, 421, 3, 10, 117⟩,
  ⟨957, 424, 3, 10, 105⟩,
  ⟨957, 425, 3, 10, 114⟩,
  ⟨957, 432, 3, 10, 105⟩,
  ⟨957, 436, 3, 10, 114⟩,
  ⟨957, 512, 4, 4, 44⟩,
  ⟨957, 513, 4, 4, 70⟩,
  ⟨957, 516, 4, 4, 70⟩,
  ⟨957, 517, 4, 6, 90⟩,
  ⟨957, 520, 4, 6, 70⟩,
  ⟨957, 521, 4, 6, 90⟩,
  ⟨957, 528, 4, 6, 70⟩,
  ⟨957, 532, 4, 6, 90⟩,
  ⟨957, 544, 4, 6, 70⟩,
  ⟨957, 545, 4, 6, 90⟩,
  ⟨957, 548, 4, 6, 90⟩,
  ⟨957, 549, 4, 8, 106⟩,
  ⟨957, 552, 4, 8, 92⟩,
  ⟨957, 553, 4, 8, 106⟩,
  ⟨957, 560, 4, 8, 92⟩,
  ⟨957, 564, 4, 8, 106⟩,
  ⟨957, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange957J0Keys : erdos1011PriceS10A7L5EdgeRange957J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange957J0Domain 957 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange957J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange957J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange957J0 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange957J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange957J0Keys erdos1011PriceS10A7L5EdgeRange957J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange957J0
