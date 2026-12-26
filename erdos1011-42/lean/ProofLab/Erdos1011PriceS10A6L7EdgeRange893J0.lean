import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange893J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 840))
def erdos1011PriceS10A6L7EdgeRange893J0Table : List Erdos1011PriceWitness := [
  ⟨893, 1, 4, 2, 44⟩,
  ⟨893, 4, 4, 2, 44⟩,
  ⟨893, 5, 4, 4, 70⟩,
  ⟨893, 8, 4, 4, 44⟩,
  ⟨893, 9, 4, 4, 70⟩,
  ⟨893, 16, 4, 4, 44⟩,
  ⟨893, 17, 4, 4, 70⟩,
  ⟨893, 20, 4, 4, 70⟩,
  ⟨893, 21, 4, 6, 90⟩,
  ⟨893, 32, 4, 4, 44⟩,
  ⟨893, 33, 4, 4, 70⟩,
  ⟨893, 36, 4, 4, 70⟩,
  ⟨893, 37, 4, 6, 90⟩,
  ⟨893, 40, 4, 6, 70⟩,
  ⟨893, 41, 4, 6, 90⟩,
  ⟨893, 64, 4, 4, 44⟩,
  ⟨893, 68, 4, 4, 70⟩,
  ⟨893, 72, 4, 6, 70⟩,
  ⟨893, 80, 4, 6, 70⟩,
  ⟨893, 84, 4, 6, 90⟩,
  ⟨893, 256, 4, 4, 44⟩,
  ⟨893, 257, 4, 4, 70⟩,
  ⟨893, 260, 4, 4, 70⟩,
  ⟨893, 261, 4, 6, 90⟩,
  ⟨893, 264, 4, 6, 70⟩,
  ⟨893, 265, 4, 6, 90⟩,
  ⟨893, 272, 4, 6, 70⟩,
  ⟨893, 273, 4, 6, 90⟩,
  ⟨893, 276, 4, 6, 90⟩,
  ⟨893, 277, 4, 8, 106⟩,
  ⟨893, 288, 4, 6, 70⟩,
  ⟨893, 289, 4, 6, 90⟩,
  ⟨893, 292, 4, 6, 90⟩,
  ⟨893, 293, 4, 8, 106⟩,
  ⟨893, 296, 4, 8, 92⟩,
  ⟨893, 297, 4, 8, 106⟩,
  ⟨893, 320, 4, 6, 70⟩,
  ⟨893, 324, 4, 6, 90⟩,
  ⟨893, 328, 4, 8, 92⟩,
  ⟨893, 336, 4, 8, 92⟩,
  ⟨893, 340, 4, 8, 106⟩,
  ⟨893, 512, 4, 4, 44⟩,
  ⟨893, 513, 4, 4, 70⟩,
  ⟨893, 516, 4, 4, 70⟩,
  ⟨893, 517, 4, 6, 90⟩,
  ⟨893, 520, 4, 6, 70⟩,
  ⟨893, 521, 4, 6, 90⟩,
  ⟨893, 528, 4, 6, 70⟩,
  ⟨893, 529, 4, 6, 90⟩,
  ⟨893, 532, 4, 6, 90⟩,
  ⟨893, 533, 4, 8, 106⟩,
  ⟨893, 544, 4, 6, 70⟩,
  ⟨893, 545, 4, 6, 90⟩,
  ⟨893, 548, 4, 6, 90⟩,
  ⟨893, 549, 4, 8, 106⟩,
  ⟨893, 552, 4, 8, 92⟩,
  ⟨893, 553, 4, 8, 106⟩,
  ⟨893, 576, 4, 6, 70⟩,
  ⟨893, 580, 4, 6, 90⟩,
  ⟨893, 584, 4, 8, 92⟩,
  ⟨893, 592, 4, 8, 92⟩,
  ⟨893, 596, 4, 8, 106⟩,
  ⟨893, 768, 4, 6, 70⟩,
  ⟨893, 769, 4, 6, 90⟩,
  ⟨893, 772, 4, 6, 90⟩,
  ⟨893, 773, 4, 8, 106⟩,
  ⟨893, 776, 3, 8, 92⟩,
  ⟨893, 777, 3, 9, 104⟩,
  ⟨893, 784, 4, 8, 92⟩,
  ⟨893, 785, 3, 8, 106⟩,
  ⟨893, 788, 3, 9, 106⟩,
  ⟨893, 789, 3, 10, 116⟩,
  ⟨893, 800, 4, 8, 92⟩,
  ⟨893, 801, 3, 9, 106⟩,
  ⟨893, 804, 3, 8, 106⟩,
  ⟨893, 805, 3, 10, 116⟩,
  ⟨893, 808, 3, 10, 104⟩,
  ⟨893, 809, 3, 10, 112⟩,
  ⟨893, 832, 3, 8, 92⟩,
  ⟨893, 836, 3, 9, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange893J0Keys : erdos1011PriceS10A6L7EdgeRange893J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange893J0Domain 893 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange893J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange893J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange893J0 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 840)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange893J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange893J0Keys erdos1011PriceS10A6L7EdgeRange893J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange893J0
