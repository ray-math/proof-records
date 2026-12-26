import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range150Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range150Table : List Erdos1011PriceWitness := [
  ⟨150, 2, 8, 10, 36⟩,
  ⟨150, 4, 8, 8, 38⟩,
  ⟨150, 16, 8, 8, 38⟩,
  ⟨150, 18, 8, 10, 54⟩,
  ⟨150, 20, 8, 8, 58⟩,
  ⟨150, 128, 8, 8, 38⟩,
  ⟨150, 130, 8, 10, 52⟩,
  ⟨150, 132, 8, 8, 56⟩,
  ⟨150, 144, 8, 8, 54⟩,
  ⟨150, 146, 8, 10, 54⟩,
  ⟨150, 148, 8, 10, 58⟩,
  ⟨151, 1, 8, 8, 44⟩,
  ⟨151, 2, 8, 10, 42⟩,
  ⟨151, 4, 8, 8, 44⟩,
  ⟨151, 5, 8, 8, 68⟩,
  ⟨151, 16, 8, 6, 44⟩,
  ⟨151, 17, 8, 8, 68⟩,
  ⟨151, 18, 6, 10, 66⟩,
  ⟨151, 20, 8, 8, 70⟩,
  ⟨151, 21, 8, 8, 80⟩,
  ⟨151, 128, 8, 6, 44⟩,
  ⟨151, 129, 8, 8, 70⟩,
  ⟨151, 130, 6, 10, 66⟩,
  ⟨151, 132, 8, 8, 68⟩,
  ⟨151, 133, 8, 8, 80⟩,
  ⟨151, 144, 8, 6, 68⟩,
  ⟨151, 145, 8, 8, 78⟩,
  ⟨151, 146, 6, 10, 74⟩,
  ⟨151, 148, 8, 8, 78⟩,
  ⟨151, 149, 8, 10, 76⟩,
  ⟨152, 8, 10, 10, 30⟩,
  ⟨152, 16, 10, 10, 30⟩,
  ⟨152, 128, 10, 8, 30⟩,
  ⟨152, 136, 10, 10, 40⟩,
  ⟨152, 144, 8, 10, 40⟩,
  ⟨153, 1, 10, 8, 38⟩,
  ⟨153, 8, 8, 10, 38⟩,
  ⟨153, 9, 8, 8, 56⟩,
  ⟨153, 16, 8, 10, 38⟩,
  ⟨153, 17, 8, 10, 56⟩,
  ⟨153, 128, 10, 8, 38⟩,
  ⟨153, 129, 8, 8, 58⟩,
  ⟨153, 136, 8, 10, 56⟩,
  ⟨153, 137, 8, 10, 58⟩,
  ⟨153, 144, 8, 8, 56⟩,
  ⟨153, 145, 8, 10, 58⟩,
  ⟨154, 2, 8, 8, 38⟩,
  ⟨154, 8, 8, 8, 38⟩,
  ⟨154, 10, 8, 8, 58⟩,
  ⟨154, 16, 8, 10, 36⟩,
  ⟨154, 18, 8, 10, 54⟩,
  ⟨154, 128, 8, 8, 38⟩,
  ⟨154, 130, 8, 8, 54⟩,
  ⟨154, 136, 8, 8, 56⟩,
  ⟨154, 138, 8, 10, 58⟩,
  ⟨154, 144, 8, 10, 52⟩,
  ⟨154, 146, 8, 10, 54⟩,
  ⟨155, 1, 8, 8, 42⟩,
  ⟨155, 2, 8, 8, 42⟩,
  ⟨155, 8, 8, 8, 42⟩,
  ⟨155, 9, 8, 8, 66⟩,
  ⟨155, 10, 8, 8, 70⟩,
  ⟨155, 16, 8, 8, 42⟩,
  ⟨155, 17, 6, 8, 66⟩,
  ⟨155, 18, 6, 8, 66⟩,
  ⟨155, 128, 8, 6, 42⟩,
  ⟨155, 129, 8, 8, 68⟩,
  ⟨155, 130, 8, 8, 66⟩,
  ⟨155, 136, 8, 8, 66⟩,
  ⟨155, 137, 8, 8, 78⟩,
  ⟨155, 138, 8, 8, 80⟩,
  ⟨155, 144, 6, 8, 66⟩,
  ⟨155, 145, 6, 10, 74⟩,
  ⟨155, 146, 6, 8, 72⟩]

theorem erdos1011PriceS10A5L9Range150Keys : erdos1011PriceS10A5L9Range150Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range150Domain 150 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range150Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range150Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range150 {R J : Nat}
    (hR : 150 ≤ R ∧ R < 156) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range150Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range150Keys erdos1011PriceS10A5L9Range150Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range150
