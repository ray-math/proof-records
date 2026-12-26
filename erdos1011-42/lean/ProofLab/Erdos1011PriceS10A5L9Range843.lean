import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range843Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range843Table : List Erdos1011PriceWitness := [
  ⟨843, 1, 6, 8, 42⟩,
  ⟨843, 2, 6, 6, 44⟩,
  ⟨843, 8, 6, 4, 44⟩,
  ⟨843, 9, 6, 8, 68⟩,
  ⟨843, 10, 6, 6, 70⟩,
  ⟨843, 64, 6, 4, 44⟩,
  ⟨843, 65, 6, 8, 68⟩,
  ⟨843, 66, 6, 6, 68⟩,
  ⟨843, 72, 6, 4, 68⟩,
  ⟨843, 73, 6, 8, 82⟩,
  ⟨843, 74, 6, 6, 82⟩,
  ⟨843, 256, 6, 6, 44⟩,
  ⟨843, 258, 6, 6, 68⟩,
  ⟨843, 264, 6, 6, 68⟩,
  ⟨843, 266, 6, 6, 84⟩,
  ⟨843, 320, 6, 6, 70⟩,
  ⟨843, 322, 6, 6, 84⟩,
  ⟨843, 328, 6, 6, 82⟩,
  ⟨843, 330, 6, 8, 88⟩,
  ⟨843, 512, 6, 8, 42⟩,
  ⟨843, 513, 4, 8, 64⟩,
  ⟨843, 514, 6, 8, 68⟩,
  ⟨843, 520, 6, 8, 68⟩,
  ⟨843, 521, 4, 8, 76⟩,
  ⟨843, 522, 6, 8, 84⟩,
  ⟨843, 576, 6, 8, 68⟩,
  ⟨843, 577, 4, 8, 76⟩,
  ⟨843, 578, 6, 8, 82⟩,
  ⟨843, 584, 6, 8, 82⟩,
  ⟨843, 585, 4, 8, 80⟩,
  ⟨843, 586, 6, 8, 86⟩,
  ⟨843, 768, 6, 8, 68⟩,
  ⟨843, 770, 4, 8, 82⟩,
  ⟨843, 776, 6, 8, 82⟩,
  ⟨843, 778, 4, 8, 88⟩,
  ⟨843, 832, 6, 8, 84⟩,
  ⟨843, 834, 4, 8, 88⟩,
  ⟨843, 840, 6, 8, 86⟩,
  ⟨843, 842, 6, 8, 84⟩,
  ⟨844, 4, 8, 8, 40⟩,
  ⟨844, 8, 8, 8, 40⟩,
  ⟨844, 64, 8, 6, 38⟩,
  ⟨844, 68, 6, 8, 64⟩,
  ⟨844, 72, 6, 6, 64⟩,
  ⟨844, 256, 8, 6, 38⟩,
  ⟨844, 260, 6, 6, 64⟩,
  ⟨844, 264, 6, 8, 64⟩,
  ⟨844, 320, 8, 6, 62⟩,
  ⟨844, 324, 6, 8, 72⟩,
  ⟨844, 328, 6, 8, 72⟩,
  ⟨844, 512, 6, 8, 40⟩,
  ⟨844, 516, 6, 8, 60⟩,
  ⟨844, 520, 6, 8, 60⟩,
  ⟨844, 576, 6, 8, 60⟩,
  ⟨844, 580, 6, 8, 70⟩,
  ⟨844, 584, 6, 8, 68⟩,
  ⟨844, 768, 6, 8, 60⟩,
  ⟨844, 772, 6, 8, 68⟩,
  ⟨844, 776, 6, 8, 70⟩,
  ⟨844, 832, 6, 8, 70⟩,
  ⟨844, 836, 6, 10, 68⟩,
  ⟨844, 840, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range843Keys : erdos1011PriceS10A5L9Range843Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range843Domain 843 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range843Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range843Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range843 {R J : Nat}
    (hR : 843 ≤ R ∧ R < 845) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range843Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range843Keys erdos1011PriceS10A5L9Range843Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range843
