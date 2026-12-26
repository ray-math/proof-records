import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange887J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A6L7EdgeRange887J0Table : List Erdos1011PriceWitness := [
  ⟨887, 1, 4, 4, 44⟩,
  ⟨887, 2, 4, 4, 44⟩,
  ⟨887, 4, 4, 2, 44⟩,
  ⟨887, 5, 4, 4, 70⟩,
  ⟨887, 16, 4, 2, 44⟩,
  ⟨887, 17, 4, 4, 70⟩,
  ⟨887, 18, 4, 4, 70⟩,
  ⟨887, 20, 4, 4, 70⟩,
  ⟨887, 21, 4, 6, 90⟩,
  ⟨887, 32, 4, 4, 44⟩,
  ⟨887, 33, 4, 6, 70⟩,
  ⟨887, 34, 4, 6, 70⟩,
  ⟨887, 36, 4, 4, 70⟩,
  ⟨887, 37, 4, 6, 90⟩,
  ⟨887, 64, 4, 4, 44⟩,
  ⟨887, 66, 4, 6, 70⟩,
  ⟨887, 68, 4, 4, 70⟩,
  ⟨887, 80, 4, 4, 70⟩,
  ⟨887, 82, 4, 6, 90⟩,
  ⟨887, 84, 4, 6, 90⟩,
  ⟨887, 256, 4, 4, 44⟩,
  ⟨887, 257, 4, 6, 70⟩,
  ⟨887, 258, 4, 6, 70⟩,
  ⟨887, 260, 4, 4, 70⟩,
  ⟨887, 261, 4, 6, 90⟩,
  ⟨887, 272, 4, 4, 70⟩,
  ⟨887, 273, 4, 6, 90⟩,
  ⟨887, 274, 4, 6, 90⟩,
  ⟨887, 276, 4, 6, 90⟩,
  ⟨887, 277, 4, 8, 106⟩,
  ⟨887, 288, 4, 6, 70⟩,
  ⟨887, 289, 4, 8, 92⟩,
  ⟨887, 290, 4, 8, 92⟩,
  ⟨887, 292, 4, 6, 90⟩,
  ⟨887, 293, 4, 8, 106⟩,
  ⟨887, 320, 4, 6, 70⟩,
  ⟨887, 322, 4, 8, 92⟩,
  ⟨887, 324, 4, 6, 90⟩,
  ⟨887, 336, 4, 6, 90⟩,
  ⟨887, 338, 4, 8, 106⟩,
  ⟨887, 340, 4, 8, 106⟩,
  ⟨887, 512, 4, 4, 44⟩,
  ⟨887, 513, 4, 6, 70⟩,
  ⟨887, 514, 4, 6, 70⟩,
  ⟨887, 516, 4, 4, 70⟩,
  ⟨887, 517, 4, 6, 90⟩,
  ⟨887, 528, 4, 4, 70⟩,
  ⟨887, 529, 4, 6, 90⟩,
  ⟨887, 530, 4, 6, 90⟩,
  ⟨887, 532, 4, 6, 90⟩,
  ⟨887, 533, 4, 8, 106⟩,
  ⟨887, 544, 4, 6, 70⟩,
  ⟨887, 545, 4, 8, 92⟩,
  ⟨887, 546, 4, 8, 92⟩,
  ⟨887, 548, 4, 6, 90⟩,
  ⟨887, 549, 4, 8, 106⟩,
  ⟨887, 576, 4, 6, 70⟩,
  ⟨887, 578, 4, 8, 92⟩,
  ⟨887, 580, 4, 6, 90⟩,
  ⟨887, 592, 4, 6, 90⟩,
  ⟨887, 594, 4, 8, 106⟩,
  ⟨887, 596, 4, 8, 106⟩,
  ⟨887, 768, 4, 6, 70⟩,
  ⟨887, 769, 4, 8, 92⟩,
  ⟨887, 770, 3, 8, 92⟩,
  ⟨887, 772, 4, 6, 90⟩,
  ⟨887, 773, 3, 9, 106⟩,
  ⟨887, 784, 4, 6, 90⟩,
  ⟨887, 785, 3, 8, 106⟩,
  ⟨887, 786, 3, 9, 104⟩,
  ⟨887, 788, 4, 8, 106⟩,
  ⟨887, 789, 3, 10, 116⟩,
  ⟨887, 800, 3, 8, 92⟩,
  ⟨887, 801, 3, 10, 104⟩,
  ⟨887, 802, 3, 10, 102⟩,
  ⟨887, 804, 3, 9, 104⟩,
  ⟨887, 805, 3, 10, 112⟩,
  ⟨887, 832, 4, 8, 92⟩,
  ⟨887, 834, 3, 10, 104⟩,
  ⟨887, 836, 3, 8, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange887J0Keys : erdos1011PriceS10A6L7EdgeRange887J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange887J0Domain 887 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange887J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange887J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange887J0 {R J : Nat}
    (hR : 887 ≤ R ∧ R < 888) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange887J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange887J0Keys erdos1011PriceS10A6L7EdgeRange887J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange887J0
