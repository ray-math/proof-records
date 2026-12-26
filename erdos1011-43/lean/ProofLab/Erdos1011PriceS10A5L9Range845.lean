import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range845Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range845Table : List Erdos1011PriceWitness := [
  ⟨845, 1, 6, 6, 42⟩,
  ⟨845, 4, 6, 6, 42⟩,
  ⟨845, 5, 6, 6, 70⟩,
  ⟨845, 8, 6, 6, 42⟩,
  ⟨845, 9, 6, 6, 68⟩,
  ⟨845, 64, 6, 4, 42⟩,
  ⟨845, 65, 6, 6, 66⟩,
  ⟨845, 68, 6, 6, 66⟩,
  ⟨845, 69, 6, 6, 84⟩,
  ⟨845, 72, 6, 6, 66⟩,
  ⟨845, 73, 6, 6, 80⟩,
  ⟨845, 256, 6, 6, 42⟩,
  ⟨845, 260, 6, 6, 66⟩,
  ⟨845, 264, 6, 6, 68⟩,
  ⟨845, 320, 6, 6, 68⟩,
  ⟨845, 324, 6, 6, 82⟩,
  ⟨845, 328, 6, 8, 82⟩,
  ⟨845, 512, 6, 8, 40⟩,
  ⟨845, 513, 6, 8, 66⟩,
  ⟨845, 516, 6, 8, 66⟩,
  ⟨845, 517, 4, 8, 80⟩,
  ⟨845, 520, 4, 8, 64⟩,
  ⟨845, 521, 4, 8, 74⟩,
  ⟨845, 576, 6, 8, 66⟩,
  ⟨845, 577, 4, 8, 78⟩,
  ⟨845, 580, 4, 8, 78⟩,
  ⟨845, 581, 4, 8, 84⟩,
  ⟨845, 584, 4, 8, 74⟩,
  ⟨845, 585, 4, 8, 76⟩,
  ⟨845, 768, 6, 8, 66⟩,
  ⟨845, 772, 4, 8, 76⟩,
  ⟨845, 776, 4, 8, 74⟩,
  ⟨845, 832, 4, 8, 80⟩,
  ⟨845, 836, 4, 8, 82⟩,
  ⟨845, 840, 4, 8, 80⟩,
  ⟨846, 2, 6, 6, 46⟩,
  ⟨846, 4, 6, 8, 44⟩,
  ⟨846, 8, 6, 6, 46⟩,
  ⟨846, 10, 6, 6, 72⟩,
  ⟨846, 64, 6, 4, 46⟩,
  ⟨846, 66, 6, 6, 70⟩,
  ⟨846, 68, 6, 8, 70⟩,
  ⟨846, 72, 6, 6, 70⟩,
  ⟨846, 74, 6, 6, 84⟩,
  ⟨846, 256, 6, 4, 44⟩,
  ⟨846, 258, 6, 6, 70⟩,
  ⟨846, 260, 6, 6, 70⟩,
  ⟨846, 264, 6, 6, 70⟩,
  ⟨846, 266, 6, 6, 86⟩,
  ⟨846, 320, 6, 4, 70⟩,
  ⟨846, 322, 6, 6, 84⟩,
  ⟨846, 324, 6, 8, 84⟩,
  ⟨846, 328, 6, 6, 82⟩,
  ⟨846, 330, 6, 8, 88⟩,
  ⟨846, 512, 6, 8, 44⟩,
  ⟨846, 514, 6, 8, 70⟩,
  ⟨846, 516, 4, 8, 68⟩,
  ⟨846, 520, 6, 8, 70⟩,
  ⟨846, 522, 4, 8, 84⟩,
  ⟨846, 576, 6, 8, 70⟩,
  ⟨846, 578, 6, 8, 84⟩,
  ⟨846, 580, 4, 8, 80⟩,
  ⟨846, 584, 4, 8, 84⟩,
  ⟨846, 586, 4, 8, 86⟩,
  ⟨846, 768, 6, 6, 70⟩,
  ⟨846, 770, 6, 8, 84⟩,
  ⟨846, 772, 4, 8, 80⟩,
  ⟨846, 776, 6, 8, 84⟩,
  ⟨846, 778, 4, 8, 90⟩,
  ⟨846, 832, 6, 8, 84⟩,
  ⟨846, 834, 6, 8, 88⟩,
  ⟨846, 836, 4, 8, 86⟩,
  ⟨846, 840, 6, 8, 86⟩,
  ⟨846, 842, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range845Keys : erdos1011PriceS10A5L9Range845Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range845Domain 845 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range845Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range845Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range845 {R J : Nat}
    (hR : 845 ≤ R ∧ R < 847) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range845Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range845Keys erdos1011PriceS10A5L9Range845Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range845
