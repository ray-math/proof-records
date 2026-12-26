import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range851Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range851Table : List Erdos1011PriceWitness := [
  ⟨851, 1, 6, 8, 48⟩,
  ⟨851, 2, 8, 6, 48⟩,
  ⟨851, 16, 8, 4, 46⟩,
  ⟨851, 17, 6, 8, 74⟩,
  ⟨851, 18, 6, 6, 74⟩,
  ⟨851, 64, 8, 6, 46⟩,
  ⟨851, 66, 6, 6, 76⟩,
  ⟨851, 80, 6, 6, 76⟩,
  ⟨851, 82, 6, 8, 90⟩,
  ⟨851, 256, 6, 8, 48⟩,
  ⟨851, 257, 6, 8, 74⟩,
  ⟨851, 258, 6, 8, 74⟩,
  ⟨851, 272, 6, 8, 74⟩,
  ⟨851, 273, 6, 8, 90⟩,
  ⟨851, 274, 6, 8, 88⟩,
  ⟨851, 320, 6, 8, 74⟩,
  ⟨851, 322, 6, 8, 90⟩,
  ⟨851, 336, 6, 8, 90⟩,
  ⟨851, 338, 6, 8, 96⟩,
  ⟨851, 512, 6, 8, 48⟩,
  ⟨851, 513, 6, 8, 74⟩,
  ⟨851, 514, 6, 8, 74⟩,
  ⟨851, 528, 6, 8, 74⟩,
  ⟨851, 529, 6, 8, 90⟩,
  ⟨851, 530, 6, 8, 88⟩,
  ⟨851, 576, 6, 8, 74⟩,
  ⟨851, 578, 6, 8, 90⟩,
  ⟨851, 592, 6, 8, 90⟩,
  ⟨851, 594, 6, 8, 96⟩,
  ⟨851, 768, 6, 8, 74⟩,
  ⟨851, 769, 4, 10, 82⟩,
  ⟨851, 770, 6, 10, 88⟩,
  ⟨851, 784, 6, 8, 90⟩,
  ⟨851, 785, 4, 10, 86⟩,
  ⟨851, 786, 6, 10, 92⟩,
  ⟨851, 832, 6, 10, 90⟩,
  ⟨851, 834, 4, 10, 92⟩,
  ⟨851, 848, 6, 10, 94⟩,
  ⟨851, 850, 6, 10, 84⟩,
  ⟨852, 4, 8, 6, 48⟩,
  ⟨852, 16, 8, 6, 46⟩,
  ⟨852, 20, 8, 6, 72⟩,
  ⟨852, 64, 8, 6, 48⟩,
  ⟨852, 68, 8, 6, 72⟩,
  ⟨852, 80, 8, 6, 72⟩,
  ⟨852, 84, 8, 8, 80⟩,
  ⟨852, 256, 8, 10, 46⟩,
  ⟨852, 260, 8, 10, 72⟩,
  ⟨852, 272, 8, 8, 72⟩,
  ⟨852, 276, 8, 10, 82⟩,
  ⟨852, 320, 8, 10, 72⟩,
  ⟨852, 324, 8, 10, 82⟩,
  ⟨852, 336, 8, 10, 82⟩,
  ⟨852, 340, 8, 10, 76⟩,
  ⟨852, 512, 8, 10, 46⟩,
  ⟨852, 516, 8, 10, 72⟩,
  ⟨852, 528, 8, 8, 72⟩,
  ⟨852, 532, 8, 10, 82⟩,
  ⟨852, 576, 8, 10, 72⟩,
  ⟨852, 580, 8, 10, 82⟩,
  ⟨852, 592, 8, 10, 82⟩,
  ⟨852, 596, 8, 10, 76⟩,
  ⟨852, 768, 6, 10, 60⟩,
  ⟨852, 772, 4, 10, 68⟩,
  ⟨852, 784, 6, 10, 70⟩,
  ⟨852, 788, 4, 10, 66⟩,
  ⟨852, 832, 4, 10, 68⟩,
  ⟨852, 836, 4, 10, 60⟩,
  ⟨852, 848, 4, 10, 66⟩,
  ⟨852, 852, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L7Range851Keys : erdos1011PriceS10A5L7Range851Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range851Domain 851 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range851Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range851Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range851 {R J : Nat}
    (hR : 851 ≤ R ∧ R < 853) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range851Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range851Keys erdos1011PriceS10A5L7Range851Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range851
