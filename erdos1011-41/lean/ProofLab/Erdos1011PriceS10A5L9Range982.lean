import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range982Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range982Table : List Erdos1011PriceWitness := [
  ⟨982, 2, 6, 4, 46⟩,
  ⟨982, 4, 6, 4, 46⟩,
  ⟨982, 16, 6, 2, 44⟩,
  ⟨982, 18, 6, 4, 74⟩,
  ⟨982, 20, 6, 4, 76⟩,
  ⟨982, 64, 6, 4, 46⟩,
  ⟨982, 66, 5, 6, 76⟩,
  ⟨982, 68, 5, 6, 76⟩,
  ⟨982, 80, 6, 4, 76⟩,
  ⟨982, 82, 4, 6, 92⟩,
  ⟨982, 84, 4, 6, 94⟩,
  ⟨982, 128, 6, 6, 46⟩,
  ⟨982, 130, 4, 6, 72⟩,
  ⟨982, 132, 4, 6, 72⟩,
  ⟨982, 144, 4, 6, 72⟩,
  ⟨982, 146, 4, 6, 86⟩,
  ⟨982, 148, 4, 6, 88⟩,
  ⟨982, 256, 6, 4, 46⟩,
  ⟨982, 258, 5, 6, 78⟩,
  ⟨982, 260, 5, 6, 76⟩,
  ⟨982, 272, 6, 4, 74⟩,
  ⟨982, 274, 4, 6, 94⟩,
  ⟨982, 276, 4, 6, 92⟩,
  ⟨982, 320, 5, 6, 76⟩,
  ⟨982, 322, 4, 6, 94⟩,
  ⟨982, 324, 4, 6, 90⟩,
  ⟨982, 336, 4, 6, 92⟩,
  ⟨982, 338, 4, 6, 102⟩,
  ⟨982, 340, 4, 6, 100⟩,
  ⟨982, 512, 6, 6, 46⟩,
  ⟨982, 514, 4, 6, 72⟩,
  ⟨982, 516, 4, 6, 72⟩,
  ⟨982, 528, 4, 6, 72⟩,
  ⟨982, 530, 4, 6, 86⟩,
  ⟨982, 532, 4, 6, 88⟩,
  ⟨982, 576, 4, 6, 72⟩,
  ⟨982, 578, 4, 8, 86⟩,
  ⟨982, 580, 4, 8, 86⟩,
  ⟨982, 592, 4, 6, 88⟩,
  ⟨982, 594, 4, 8, 94⟩,
  ⟨982, 596, 4, 8, 96⟩,
  ⟨982, 640, 4, 8, 66⟩,
  ⟨982, 642, 3, 8, 80⟩,
  ⟨982, 644, 3, 8, 82⟩,
  ⟨982, 656, 4, 8, 82⟩,
  ⟨982, 658, 3, 8, 87⟩,
  ⟨982, 660, 3, 8, 91⟩,
  ⟨982, 768, 4, 6, 72⟩,
  ⟨982, 770, 4, 8, 88⟩,
  ⟨982, 772, 4, 8, 86⟩,
  ⟨982, 784, 4, 6, 86⟩,
  ⟨982, 786, 4, 8, 96⟩,
  ⟨982, 788, 4, 8, 94⟩,
  ⟨982, 832, 4, 8, 86⟩,
  ⟨982, 834, 4, 8, 96⟩,
  ⟨982, 836, 4, 8, 92⟩,
  ⟨982, 848, 4, 8, 94⟩,
  ⟨982, 850, 4, 8, 98⟩,
  ⟨982, 852, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range982Keys : erdos1011PriceS10A5L9Range982Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range982Domain 982 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range982Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range982Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range982 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range982Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range982Keys erdos1011PriceS10A5L9Range982Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range982
