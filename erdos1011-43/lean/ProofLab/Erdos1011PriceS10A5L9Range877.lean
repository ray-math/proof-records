import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range877Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range877Table : List Erdos1011PriceWitness := [
  ⟨877, 1, 6, 4, 44⟩,
  ⟨877, 4, 6, 4, 44⟩,
  ⟨877, 5, 4, 6, 72⟩,
  ⟨877, 8, 6, 4, 44⟩,
  ⟨877, 9, 4, 6, 70⟩,
  ⟨877, 32, 6, 4, 44⟩,
  ⟨877, 33, 4, 6, 70⟩,
  ⟨877, 36, 4, 6, 70⟩,
  ⟨877, 37, 4, 6, 86⟩,
  ⟨877, 40, 4, 6, 72⟩,
  ⟨877, 41, 4, 6, 86⟩,
  ⟨877, 64, 6, 4, 44⟩,
  ⟨877, 65, 4, 6, 70⟩,
  ⟨877, 68, 4, 6, 70⟩,
  ⟨877, 69, 4, 6, 86⟩,
  ⟨877, 72, 4, 6, 70⟩,
  ⟨877, 73, 4, 6, 82⟩,
  ⟨877, 256, 6, 4, 44⟩,
  ⟨877, 260, 4, 6, 70⟩,
  ⟨877, 264, 4, 6, 70⟩,
  ⟨877, 288, 4, 6, 70⟩,
  ⟨877, 292, 4, 6, 82⟩,
  ⟨877, 296, 4, 6, 86⟩,
  ⟨877, 320, 4, 6, 72⟩,
  ⟨877, 324, 4, 6, 86⟩,
  ⟨877, 328, 4, 6, 86⟩,
  ⟨877, 512, 4, 6, 44⟩,
  ⟨877, 513, 4, 6, 66⟩,
  ⟨877, 516, 4, 6, 66⟩,
  ⟨877, 517, 4, 8, 82⟩,
  ⟨877, 520, 4, 6, 66⟩,
  ⟨877, 521, 4, 8, 80⟩,
  ⟨877, 544, 4, 6, 66⟩,
  ⟨877, 545, 4, 8, 80⟩,
  ⟨877, 548, 4, 8, 80⟩,
  ⟨877, 549, 3, 8, 89⟩,
  ⟨877, 552, 4, 8, 82⟩,
  ⟨877, 553, 3, 8, 89⟩,
  ⟨877, 576, 4, 6, 66⟩,
  ⟨877, 577, 4, 8, 80⟩,
  ⟨877, 580, 4, 8, 80⟩,
  ⟨877, 581, 3, 8, 89⟩,
  ⟨877, 584, 4, 8, 80⟩,
  ⟨877, 585, 3, 8, 83⟩,
  ⟨877, 768, 4, 6, 66⟩,
  ⟨877, 772, 4, 8, 80⟩,
  ⟨877, 776, 4, 8, 80⟩,
  ⟨877, 800, 4, 8, 80⟩,
  ⟨877, 804, 3, 8, 83⟩,
  ⟨877, 808, 3, 8, 89⟩,
  ⟨877, 832, 4, 8, 82⟩,
  ⟨877, 836, 3, 8, 89⟩,
  ⟨877, 840, 3, 8, 89⟩]

theorem erdos1011PriceS10A5L9Range877Keys : erdos1011PriceS10A5L9Range877Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range877Domain 877 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range877Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range877Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range877 {R J : Nat}
    (hR : 877 ≤ R ∧ R < 878) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range877Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range877Keys erdos1011PriceS10A5L9Range877Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range877
