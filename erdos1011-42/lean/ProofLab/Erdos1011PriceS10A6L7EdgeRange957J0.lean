import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange957J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L7EdgeRange957J0Table : List Erdos1011PriceWitness := [
  ⟨957, 1, 4, 0, 40⟩,
  ⟨957, 4, 4, 2, 42⟩,
  ⟨957, 5, 4, 2, 66⟩,
  ⟨957, 8, 4, 4, 42⟩,
  ⟨957, 9, 4, 4, 66⟩,
  ⟨957, 16, 4, 4, 42⟩,
  ⟨957, 17, 4, 4, 66⟩,
  ⟨957, 20, 4, 4, 68⟩,
  ⟨957, 21, 4, 4, 86⟩,
  ⟨957, 32, 4, 2, 42⟩,
  ⟨957, 33, 4, 2, 66⟩,
  ⟨957, 36, 4, 4, 66⟩,
  ⟨957, 37, 4, 4, 84⟩,
  ⟨957, 40, 4, 4, 68⟩,
  ⟨957, 41, 4, 4, 86⟩,
  ⟨957, 128, 4, 4, 42⟩,
  ⟨957, 129, 4, 4, 66⟩,
  ⟨957, 132, 4, 4, 68⟩,
  ⟨957, 133, 4, 4, 86⟩,
  ⟨957, 136, 4, 6, 68⟩,
  ⟨957, 137, 4, 6, 86⟩,
  ⟨957, 144, 4, 6, 68⟩,
  ⟨957, 145, 4, 6, 86⟩,
  ⟨957, 148, 4, 6, 88⟩,
  ⟨957, 149, 4, 6, 100⟩,
  ⟨957, 160, 4, 4, 68⟩,
  ⟨957, 161, 4, 4, 86⟩,
  ⟨957, 164, 4, 6, 86⟩,
  ⟨957, 165, 4, 6, 98⟩,
  ⟨957, 168, 4, 6, 88⟩,
  ⟨957, 169, 4, 6, 100⟩,
  ⟨957, 256, 4, 4, 42⟩,
  ⟨957, 257, 4, 4, 66⟩,
  ⟨957, 260, 4, 4, 68⟩,
  ⟨957, 261, 4, 4, 86⟩,
  ⟨957, 264, 4, 6, 68⟩,
  ⟨957, 265, 4, 6, 86⟩,
  ⟨957, 272, 4, 6, 68⟩,
  ⟨957, 273, 4, 6, 86⟩,
  ⟨957, 276, 4, 6, 88⟩,
  ⟨957, 277, 4, 6, 100⟩,
  ⟨957, 288, 4, 4, 68⟩,
  ⟨957, 289, 4, 4, 86⟩,
  ⟨957, 292, 4, 6, 86⟩,
  ⟨957, 293, 4, 6, 98⟩,
  ⟨957, 296, 4, 6, 88⟩,
  ⟨957, 297, 4, 6, 100⟩,
  ⟨957, 384, 4, 6, 68⟩,
  ⟨957, 385, 4, 6, 86⟩,
  ⟨957, 388, 3, 7, 88⟩,
  ⟨957, 389, 3, 7, 99⟩,
  ⟨957, 392, 3, 8, 86⟩,
  ⟨957, 393, 3, 8, 97⟩,
  ⟨957, 400, 3, 8, 86⟩,
  ⟨957, 401, 3, 8, 97⟩,
  ⟨957, 404, 3, 8, 99⟩,
  ⟨957, 405, 3, 9, 106⟩,
  ⟨957, 416, 3, 7, 88⟩,
  ⟨957, 417, 3, 7, 99⟩,
  ⟨957, 420, 3, 7, 99⟩,
  ⟨957, 421, 3, 8, 107⟩,
  ⟨957, 424, 3, 8, 99⟩,
  ⟨957, 425, 3, 9, 106⟩,
  ⟨957, 512, 4, 4, 42⟩,
  ⟨957, 513, 4, 4, 66⟩,
  ⟨957, 516, 4, 4, 68⟩,
  ⟨957, 517, 4, 4, 86⟩,
  ⟨957, 520, 4, 6, 68⟩,
  ⟨957, 521, 4, 6, 86⟩,
  ⟨957, 528, 4, 6, 68⟩,
  ⟨957, 529, 4, 6, 86⟩,
  ⟨957, 532, 4, 6, 88⟩,
  ⟨957, 533, 4, 6, 100⟩,
  ⟨957, 544, 4, 4, 68⟩,
  ⟨957, 545, 4, 4, 86⟩,
  ⟨957, 548, 4, 6, 86⟩,
  ⟨957, 549, 4, 6, 98⟩,
  ⟨957, 552, 4, 6, 88⟩,
  ⟨957, 553, 4, 6, 100⟩,
  ⟨957, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange957J0Keys : erdos1011PriceS10A6L7EdgeRange957J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange957J0Domain 957 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange957J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange957J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange957J0 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange957J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange957J0Keys erdos1011PriceS10A6L7EdgeRange957J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange957J0
