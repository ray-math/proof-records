import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange943J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L7EdgeRange943J0Table : List Erdos1011PriceWitness := [
  ⟨943, 1, 4, 2, 42⟩,
  ⟨943, 2, 4, 4, 42⟩,
  ⟨943, 4, 4, 4, 42⟩,
  ⟨943, 5, 4, 4, 68⟩,
  ⟨943, 8, 4, 2, 42⟩,
  ⟨943, 9, 4, 4, 66⟩,
  ⟨943, 10, 4, 4, 68⟩,
  ⟨943, 32, 4, 0, 40⟩,
  ⟨943, 33, 4, 2, 66⟩,
  ⟨943, 34, 4, 4, 66⟩,
  ⟨943, 36, 4, 4, 66⟩,
  ⟨943, 37, 4, 4, 86⟩,
  ⟨943, 40, 4, 2, 66⟩,
  ⟨943, 41, 4, 4, 84⟩,
  ⟨943, 42, 4, 4, 86⟩,
  ⟨943, 128, 4, 4, 42⟩,
  ⟨943, 129, 4, 4, 68⟩,
  ⟨943, 130, 4, 6, 68⟩,
  ⟨943, 132, 4, 6, 68⟩,
  ⟨943, 133, 4, 6, 88⟩,
  ⟨943, 136, 4, 4, 68⟩,
  ⟨943, 137, 4, 6, 86⟩,
  ⟨943, 138, 4, 6, 88⟩,
  ⟨943, 160, 4, 4, 66⟩,
  ⟨943, 161, 4, 4, 86⟩,
  ⟨943, 162, 4, 6, 86⟩,
  ⟨943, 164, 4, 6, 86⟩,
  ⟨943, 165, 4, 6, 100⟩,
  ⟨943, 168, 4, 4, 86⟩,
  ⟨943, 169, 4, 6, 98⟩,
  ⟨943, 170, 4, 6, 100⟩,
  ⟨943, 256, 4, 4, 42⟩,
  ⟨943, 257, 4, 4, 68⟩,
  ⟨943, 258, 4, 6, 68⟩,
  ⟨943, 260, 4, 6, 68⟩,
  ⟨943, 261, 4, 6, 88⟩,
  ⟨943, 264, 4, 4, 68⟩,
  ⟨943, 265, 4, 6, 86⟩,
  ⟨943, 266, 4, 6, 88⟩,
  ⟨943, 288, 4, 4, 66⟩,
  ⟨943, 289, 4, 4, 86⟩,
  ⟨943, 290, 4, 6, 86⟩,
  ⟨943, 292, 4, 6, 86⟩,
  ⟨943, 293, 4, 6, 100⟩,
  ⟨943, 296, 4, 4, 86⟩,
  ⟨943, 297, 4, 6, 98⟩,
  ⟨943, 298, 4, 6, 100⟩,
  ⟨943, 384, 4, 6, 68⟩,
  ⟨943, 385, 3, 7, 88⟩,
  ⟨943, 386, 3, 8, 86⟩,
  ⟨943, 388, 3, 8, 86⟩,
  ⟨943, 389, 3, 8, 99⟩,
  ⟨943, 392, 3, 7, 88⟩,
  ⟨943, 393, 3, 7, 99⟩,
  ⟨943, 394, 3, 8, 99⟩,
  ⟨943, 416, 4, 6, 86⟩,
  ⟨943, 417, 3, 7, 99⟩,
  ⟨943, 418, 3, 8, 97⟩,
  ⟨943, 420, 3, 8, 97⟩,
  ⟨943, 421, 3, 9, 106⟩,
  ⟨943, 424, 3, 7, 99⟩,
  ⟨943, 425, 3, 8, 107⟩,
  ⟨943, 426, 3, 9, 106⟩,
  ⟨943, 512, 4, 4, 42⟩,
  ⟨943, 513, 4, 4, 68⟩,
  ⟨943, 514, 4, 6, 68⟩,
  ⟨943, 516, 4, 6, 68⟩,
  ⟨943, 517, 4, 6, 88⟩,
  ⟨943, 520, 4, 4, 68⟩,
  ⟨943, 521, 4, 6, 86⟩,
  ⟨943, 522, 4, 6, 88⟩,
  ⟨943, 544, 4, 4, 66⟩,
  ⟨943, 545, 4, 4, 86⟩,
  ⟨943, 546, 4, 6, 86⟩,
  ⟨943, 548, 4, 6, 86⟩,
  ⟨943, 549, 4, 6, 100⟩,
  ⟨943, 552, 4, 4, 86⟩,
  ⟨943, 553, 4, 6, 98⟩,
  ⟨943, 554, 4, 6, 100⟩,
  ⟨943, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange943J0Keys : erdos1011PriceS10A6L7EdgeRange943J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange943J0Domain 943 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange943J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange943J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange943J0 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange943J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange943J0Keys erdos1011PriceS10A6L7EdgeRange943J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange943J0
