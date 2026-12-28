import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range198Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range198Table : List Erdos1011PriceWitness := [
  ⟨198, 2, 6, 6, 28⟩,
  ⟨198, 4, 6, 6, 28⟩,
  ⟨198, 64, 6, 6, 28⟩,
  ⟨198, 66, 6, 8, 42⟩,
  ⟨198, 68, 6, 6, 44⟩,
  ⟨198, 128, 6, 6, 28⟩,
  ⟨198, 130, 6, 8, 40⟩,
  ⟨198, 132, 6, 8, 42⟩,
  ⟨199, 1, 6, 4, 32⟩,
  ⟨199, 2, 6, 6, 32⟩,
  ⟨199, 4, 6, 6, 32⟩,
  ⟨199, 5, 6, 6, 50⟩,
  ⟨199, 64, 6, 6, 32⟩,
  ⟨199, 65, 6, 6, 50⟩,
  ⟨199, 66, 4, 8, 48⟩,
  ⟨199, 68, 6, 6, 52⟩,
  ⟨199, 69, 4, 6, 60⟩,
  ⟨199, 128, 6, 4, 32⟩,
  ⟨199, 129, 6, 6, 52⟩,
  ⟨199, 130, 4, 6, 50⟩,
  ⟨199, 132, 6, 6, 50⟩,
  ⟨199, 133, 6, 6, 62⟩,
  ⟨200, 8, 8, 6, 24⟩,
  ⟨200, 64, 8, 8, 24⟩,
  ⟨200, 72, 6, 8, 32⟩,
  ⟨200, 128, 8, 8, 24⟩,
  ⟨200, 136, 8, 8, 32⟩,
  ⟨201, 1, 6, 6, 30⟩,
  ⟨201, 8, 6, 6, 30⟩,
  ⟨201, 9, 6, 6, 42⟩,
  ⟨201, 64, 6, 8, 28⟩,
  ⟨201, 65, 6, 8, 42⟩,
  ⟨201, 72, 6, 8, 40⟩,
  ⟨201, 73, 6, 8, 42⟩,
  ⟨201, 128, 6, 6, 30⟩,
  ⟨201, 129, 6, 6, 46⟩,
  ⟨201, 136, 6, 6, 44⟩,
  ⟨201, 137, 6, 8, 46⟩,
  ⟨202, 2, 8, 6, 30⟩,
  ⟨202, 8, 8, 6, 30⟩,
  ⟨202, 10, 6, 6, 46⟩,
  ⟨202, 64, 6, 8, 30⟩,
  ⟨202, 66, 6, 8, 44⟩,
  ⟨202, 72, 6, 6, 44⟩,
  ⟨202, 74, 6, 8, 46⟩,
  ⟨202, 128, 6, 8, 30⟩,
  ⟨202, 130, 6, 6, 44⟩,
  ⟨202, 136, 6, 8, 44⟩,
  ⟨202, 138, 6, 8, 46⟩,
  ⟨203, 1, 6, 6, 32⟩,
  ⟨203, 2, 6, 6, 32⟩,
  ⟨203, 8, 6, 4, 32⟩,
  ⟨203, 9, 6, 6, 50⟩,
  ⟨203, 10, 6, 6, 52⟩,
  ⟨203, 64, 6, 6, 32⟩,
  ⟨203, 65, 4, 6, 50⟩,
  ⟨203, 66, 4, 6, 50⟩,
  ⟨203, 72, 4, 6, 50⟩,
  ⟨203, 73, 4, 6, 54⟩,
  ⟨203, 74, 4, 8, 56⟩,
  ⟨203, 128, 6, 6, 32⟩,
  ⟨203, 129, 6, 6, 54⟩,
  ⟨203, 130, 6, 6, 50⟩,
  ⟨203, 136, 6, 6, 50⟩,
  ⟨203, 137, 4, 6, 62⟩,
  ⟨203, 138, 4, 6, 60⟩,
  ⟨204, 4, 6, 6, 28⟩,
  ⟨204, 8, 6, 6, 28⟩,
  ⟨204, 64, 6, 6, 28⟩,
  ⟨204, 68, 6, 8, 42⟩,
  ⟨204, 72, 6, 8, 40⟩,
  ⟨204, 128, 6, 6, 28⟩,
  ⟨204, 132, 6, 6, 44⟩,
  ⟨204, 136, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range198Keys : erdos1011PriceS9A4L9Range198Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range198Domain 198 7 := by decide +kernel

theorem erdos1011PriceS9A4L9Range198Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range198Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range198 {R J : Nat}
    (hR : 198 ≤ R ∧ R < 205) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range198Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range198Keys erdos1011PriceS9A4L9Range198Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range198
