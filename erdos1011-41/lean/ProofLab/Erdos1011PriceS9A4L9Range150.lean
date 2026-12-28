import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range150Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range150Table : List Erdos1011PriceWitness := [
  ⟨150, 2, 6, 8, 28⟩,
  ⟨150, 4, 6, 6, 30⟩,
  ⟨150, 16, 6, 6, 30⟩,
  ⟨150, 18, 6, 8, 42⟩,
  ⟨150, 20, 6, 6, 46⟩,
  ⟨150, 128, 6, 6, 30⟩,
  ⟨150, 130, 6, 8, 40⟩,
  ⟨150, 132, 6, 6, 44⟩,
  ⟨150, 144, 6, 6, 42⟩,
  ⟨150, 146, 6, 8, 42⟩,
  ⟨150, 148, 6, 8, 46⟩,
  ⟨151, 1, 6, 6, 34⟩,
  ⟨151, 2, 6, 8, 32⟩,
  ⟨151, 4, 6, 6, 34⟩,
  ⟨151, 5, 6, 6, 52⟩,
  ⟨151, 16, 6, 4, 34⟩,
  ⟨151, 17, 6, 6, 52⟩,
  ⟨151, 18, 4, 8, 50⟩,
  ⟨151, 20, 6, 6, 54⟩,
  ⟨151, 21, 6, 6, 62⟩,
  ⟨151, 128, 6, 4, 34⟩,
  ⟨151, 129, 6, 6, 54⟩,
  ⟨151, 130, 4, 8, 50⟩,
  ⟨151, 132, 6, 6, 52⟩,
  ⟨151, 133, 6, 6, 62⟩,
  ⟨151, 144, 6, 4, 52⟩,
  ⟨151, 145, 6, 6, 60⟩,
  ⟨151, 146, 4, 8, 56⟩,
  ⟨151, 148, 6, 6, 60⟩,
  ⟨151, 149, 6, 8, 60⟩,
  ⟨152, 8, 8, 8, 24⟩,
  ⟨152, 16, 8, 8, 24⟩,
  ⟨152, 128, 8, 6, 24⟩,
  ⟨152, 136, 8, 8, 32⟩,
  ⟨152, 144, 6, 8, 32⟩,
  ⟨153, 1, 8, 6, 30⟩,
  ⟨153, 8, 6, 8, 30⟩,
  ⟨153, 9, 6, 6, 44⟩,
  ⟨153, 16, 6, 8, 30⟩,
  ⟨153, 17, 6, 8, 44⟩,
  ⟨153, 128, 8, 6, 30⟩,
  ⟨153, 129, 6, 6, 46⟩,
  ⟨153, 136, 6, 8, 44⟩,
  ⟨153, 137, 6, 8, 46⟩,
  ⟨153, 144, 6, 6, 44⟩,
  ⟨153, 145, 6, 8, 46⟩,
  ⟨154, 2, 6, 6, 30⟩,
  ⟨154, 8, 6, 6, 30⟩,
  ⟨154, 10, 6, 6, 46⟩,
  ⟨154, 16, 6, 8, 28⟩,
  ⟨154, 18, 6, 8, 42⟩,
  ⟨154, 128, 6, 6, 30⟩,
  ⟨154, 130, 6, 6, 42⟩,
  ⟨154, 136, 6, 6, 44⟩,
  ⟨154, 138, 6, 8, 46⟩,
  ⟨154, 144, 6, 8, 40⟩,
  ⟨154, 146, 6, 8, 42⟩,
  ⟨155, 1, 6, 6, 32⟩,
  ⟨155, 2, 6, 6, 32⟩,
  ⟨155, 8, 6, 6, 32⟩,
  ⟨155, 9, 6, 6, 50⟩,
  ⟨155, 10, 6, 6, 54⟩,
  ⟨155, 16, 6, 6, 32⟩,
  ⟨155, 17, 4, 6, 50⟩,
  ⟨155, 18, 4, 6, 50⟩,
  ⟨155, 128, 6, 4, 32⟩,
  ⟨155, 129, 6, 6, 52⟩,
  ⟨155, 130, 6, 6, 50⟩,
  ⟨155, 136, 6, 6, 50⟩,
  ⟨155, 137, 4, 6, 60⟩,
  ⟨155, 138, 4, 6, 62⟩,
  ⟨155, 144, 4, 6, 50⟩,
  ⟨155, 145, 4, 8, 56⟩,
  ⟨155, 146, 4, 6, 54⟩]

theorem erdos1011PriceS9A4L9Range150Keys : erdos1011PriceS9A4L9Range150Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range150Domain 150 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range150Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range150Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range150 {R J : Nat}
    (hR : 150 ≤ R ∧ R < 156) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range150Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range150Keys erdos1011PriceS9A4L9Range150Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range150
