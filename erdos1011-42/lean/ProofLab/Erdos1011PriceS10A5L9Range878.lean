import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range878Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range878Table : List Erdos1011PriceWitness := [
  ⟨878, 2, 6, 4, 46⟩,
  ⟨878, 4, 6, 6, 46⟩,
  ⟨878, 8, 6, 4, 46⟩,
  ⟨878, 10, 5, 6, 76⟩,
  ⟨878, 32, 6, 4, 46⟩,
  ⟨878, 34, 5, 6, 76⟩,
  ⟨878, 36, 4, 6, 72⟩,
  ⟨878, 40, 5, 6, 78⟩,
  ⟨878, 42, 4, 6, 94⟩,
  ⟨878, 64, 6, 4, 46⟩,
  ⟨878, 66, 5, 6, 76⟩,
  ⟨878, 68, 4, 6, 72⟩,
  ⟨878, 72, 5, 6, 76⟩,
  ⟨878, 74, 4, 6, 90⟩,
  ⟨878, 256, 6, 2, 44⟩,
  ⟨878, 258, 6, 4, 76⟩,
  ⟨878, 260, 4, 6, 72⟩,
  ⟨878, 264, 6, 4, 74⟩,
  ⟨878, 266, 4, 6, 92⟩,
  ⟨878, 288, 6, 4, 74⟩,
  ⟨878, 290, 4, 6, 92⟩,
  ⟨878, 292, 4, 6, 86⟩,
  ⟨878, 296, 4, 6, 94⟩,
  ⟨878, 298, 4, 6, 102⟩,
  ⟨878, 320, 6, 4, 76⟩,
  ⟨878, 322, 4, 6, 94⟩,
  ⟨878, 324, 4, 6, 88⟩,
  ⟨878, 328, 4, 6, 92⟩,
  ⟨878, 330, 4, 6, 100⟩,
  ⟨878, 512, 6, 6, 46⟩,
  ⟨878, 514, 4, 6, 72⟩,
  ⟨878, 516, 4, 8, 66⟩,
  ⟨878, 520, 4, 6, 72⟩,
  ⟨878, 522, 4, 8, 86⟩,
  ⟨878, 544, 4, 6, 72⟩,
  ⟨878, 546, 4, 8, 86⟩,
  ⟨878, 548, 3, 8, 80⟩,
  ⟨878, 552, 4, 8, 88⟩,
  ⟨878, 554, 4, 8, 96⟩,
  ⟨878, 576, 4, 6, 72⟩,
  ⟨878, 578, 4, 8, 86⟩,
  ⟨878, 580, 3, 8, 82⟩,
  ⟨878, 584, 4, 8, 86⟩,
  ⟨878, 586, 4, 8, 92⟩,
  ⟨878, 768, 4, 6, 72⟩,
  ⟨878, 770, 4, 6, 88⟩,
  ⟨878, 772, 4, 8, 82⟩,
  ⟨878, 776, 4, 6, 86⟩,
  ⟨878, 778, 4, 8, 94⟩,
  ⟨878, 800, 4, 6, 86⟩,
  ⟨878, 802, 4, 8, 94⟩,
  ⟨878, 804, 3, 8, 87⟩,
  ⟨878, 808, 4, 8, 96⟩,
  ⟨878, 810, 4, 8, 98⟩,
  ⟨878, 832, 4, 6, 88⟩,
  ⟨878, 834, 4, 8, 96⟩,
  ⟨878, 836, 3, 8, 91⟩,
  ⟨878, 840, 4, 8, 94⟩,
  ⟨878, 842, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range878Keys : erdos1011PriceS10A5L9Range878Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range878Domain 878 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range878Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range878Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range878 {R J : Nat}
    (hR : 878 ≤ R ∧ R < 879) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range878Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range878Keys erdos1011PriceS10A5L9Range878Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range878
