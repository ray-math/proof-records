import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange879J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 836))
def erdos1011PriceS10A6L7EdgeRange879J0Table : List Erdos1011PriceWitness := [
  ⟨879, 1, 4, 4, 44⟩,
  ⟨879, 2, 4, 4, 44⟩,
  ⟨879, 4, 4, 4, 44⟩,
  ⟨879, 5, 4, 6, 70⟩,
  ⟨879, 8, 4, 2, 44⟩,
  ⟨879, 9, 4, 4, 70⟩,
  ⟨879, 10, 4, 4, 70⟩,
  ⟨879, 32, 4, 2, 44⟩,
  ⟨879, 33, 4, 4, 70⟩,
  ⟨879, 34, 4, 4, 70⟩,
  ⟨879, 36, 4, 4, 70⟩,
  ⟨879, 37, 4, 6, 90⟩,
  ⟨879, 40, 4, 4, 70⟩,
  ⟨879, 41, 4, 6, 90⟩,
  ⟨879, 42, 4, 6, 90⟩,
  ⟨879, 64, 4, 4, 44⟩,
  ⟨879, 66, 4, 6, 70⟩,
  ⟨879, 68, 4, 6, 70⟩,
  ⟨879, 72, 4, 4, 70⟩,
  ⟨879, 74, 4, 6, 90⟩,
  ⟨879, 256, 4, 4, 44⟩,
  ⟨879, 257, 4, 6, 70⟩,
  ⟨879, 258, 4, 6, 70⟩,
  ⟨879, 260, 4, 6, 70⟩,
  ⟨879, 261, 4, 8, 92⟩,
  ⟨879, 264, 4, 4, 70⟩,
  ⟨879, 265, 4, 6, 90⟩,
  ⟨879, 266, 4, 6, 90⟩,
  ⟨879, 288, 4, 4, 70⟩,
  ⟨879, 289, 4, 6, 90⟩,
  ⟨879, 290, 4, 6, 90⟩,
  ⟨879, 292, 4, 6, 90⟩,
  ⟨879, 293, 4, 8, 106⟩,
  ⟨879, 296, 4, 6, 90⟩,
  ⟨879, 297, 4, 8, 106⟩,
  ⟨879, 298, 4, 8, 106⟩,
  ⟨879, 320, 4, 6, 70⟩,
  ⟨879, 322, 4, 8, 92⟩,
  ⟨879, 324, 4, 8, 92⟩,
  ⟨879, 328, 4, 6, 90⟩,
  ⟨879, 330, 4, 8, 106⟩,
  ⟨879, 512, 4, 4, 44⟩,
  ⟨879, 513, 4, 6, 70⟩,
  ⟨879, 514, 4, 6, 70⟩,
  ⟨879, 516, 4, 6, 70⟩,
  ⟨879, 517, 4, 8, 92⟩,
  ⟨879, 520, 4, 4, 70⟩,
  ⟨879, 521, 4, 6, 90⟩,
  ⟨879, 522, 4, 6, 90⟩,
  ⟨879, 544, 4, 4, 70⟩,
  ⟨879, 545, 4, 6, 90⟩,
  ⟨879, 546, 4, 6, 90⟩,
  ⟨879, 548, 4, 6, 90⟩,
  ⟨879, 549, 4, 8, 106⟩,
  ⟨879, 552, 4, 6, 90⟩,
  ⟨879, 553, 4, 8, 106⟩,
  ⟨879, 554, 4, 8, 106⟩,
  ⟨879, 576, 4, 6, 70⟩,
  ⟨879, 578, 4, 8, 92⟩,
  ⟨879, 580, 4, 8, 92⟩,
  ⟨879, 584, 4, 6, 90⟩,
  ⟨879, 586, 4, 8, 106⟩,
  ⟨879, 768, 4, 6, 70⟩,
  ⟨879, 769, 4, 8, 92⟩,
  ⟨879, 770, 4, 8, 92⟩,
  ⟨879, 772, 3, 8, 92⟩,
  ⟨879, 773, 3, 10, 104⟩,
  ⟨879, 776, 4, 6, 90⟩,
  ⟨879, 777, 3, 8, 106⟩,
  ⟨879, 778, 3, 9, 106⟩,
  ⟨879, 800, 4, 6, 90⟩,
  ⟨879, 801, 3, 9, 106⟩,
  ⟨879, 802, 3, 8, 106⟩,
  ⟨879, 804, 3, 9, 104⟩,
  ⟨879, 805, 3, 10, 112⟩,
  ⟨879, 808, 4, 8, 106⟩,
  ⟨879, 809, 3, 10, 116⟩,
  ⟨879, 810, 3, 10, 116⟩,
  ⟨879, 832, 3, 8, 92⟩,
  ⟨879, 834, 3, 10, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange879J0Keys : erdos1011PriceS10A6L7EdgeRange879J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange879J0Domain 879 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange879J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange879J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange879J0 {R J : Nat}
    (hR : 879 ≤ R ∧ R < 880) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 836)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange879J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange879J0Keys erdos1011PriceS10A6L7EdgeRange879J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange879J0
