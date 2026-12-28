import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range878Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range878Table : List Erdos1011PriceWitness := [
  ⟨878, 2, 6, 4, 48⟩,
  ⟨878, 4, 6, 6, 48⟩,
  ⟨878, 8, 6, 4, 48⟩,
  ⟨878, 10, 6, 6, 78⟩,
  ⟨878, 32, 6, 4, 48⟩,
  ⟨878, 34, 6, 6, 78⟩,
  ⟨878, 36, 6, 6, 80⟩,
  ⟨878, 40, 6, 6, 80⟩,
  ⟨878, 42, 6, 6, 100⟩,
  ⟨878, 64, 6, 4, 48⟩,
  ⟨878, 66, 6, 6, 80⟩,
  ⟨878, 68, 6, 6, 80⟩,
  ⟨878, 72, 6, 6, 78⟩,
  ⟨878, 74, 6, 6, 100⟩,
  ⟨878, 256, 6, 6, 48⟩,
  ⟨878, 258, 6, 6, 80⟩,
  ⟨878, 260, 4, 8, 76⟩,
  ⟨878, 264, 6, 6, 80⟩,
  ⟨878, 266, 4, 8, 98⟩,
  ⟨878, 288, 6, 6, 80⟩,
  ⟨878, 290, 4, 8, 98⟩,
  ⟨878, 292, 4, 8, 92⟩,
  ⟨878, 296, 4, 8, 100⟩,
  ⟨878, 298, 4, 8, 108⟩,
  ⟨878, 320, 6, 6, 80⟩,
  ⟨878, 322, 4, 8, 100⟩,
  ⟨878, 324, 4, 8, 92⟩,
  ⟨878, 328, 4, 8, 98⟩,
  ⟨878, 330, 4, 8, 108⟩,
  ⟨878, 512, 6, 6, 48⟩,
  ⟨878, 514, 6, 6, 80⟩,
  ⟨878, 516, 4, 8, 76⟩,
  ⟨878, 520, 6, 6, 80⟩,
  ⟨878, 522, 4, 8, 98⟩,
  ⟨878, 544, 6, 6, 80⟩,
  ⟨878, 546, 4, 8, 98⟩,
  ⟨878, 548, 4, 8, 92⟩,
  ⟨878, 552, 4, 8, 100⟩,
  ⟨878, 554, 4, 8, 108⟩,
  ⟨878, 576, 6, 6, 80⟩,
  ⟨878, 578, 4, 8, 100⟩,
  ⟨878, 580, 4, 8, 92⟩,
  ⟨878, 584, 4, 8, 98⟩,
  ⟨878, 586, 4, 8, 108⟩,
  ⟨878, 768, 4, 8, 76⟩,
  ⟨878, 770, 4, 8, 92⟩,
  ⟨878, 772, 4, 10, 86⟩,
  ⟨878, 776, 4, 8, 92⟩,
  ⟨878, 778, 4, 8, 102⟩,
  ⟨878, 800, 4, 8, 92⟩,
  ⟨878, 802, 4, 8, 102⟩,
  ⟨878, 804, 3, 10, 93⟩,
  ⟨878, 808, 4, 10, 102⟩,
  ⟨878, 810, 4, 10, 102⟩,
  ⟨878, 832, 4, 8, 92⟩,
  ⟨878, 834, 4, 10, 102⟩,
  ⟨878, 836, 3, 10, 93⟩,
  ⟨878, 840, 4, 8, 102⟩,
  ⟨878, 842, 4, 10, 102⟩]

theorem erdos1011PriceS10A5L7Range878Keys : erdos1011PriceS10A5L7Range878Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range878Domain 878 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range878Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range878Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range878 {R J : Nat}
    (hR : 878 ≤ R ∧ R < 879) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range878Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range878Keys erdos1011PriceS10A5L7Range878Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range878
