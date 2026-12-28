import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range142Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range142Table : List Erdos1011PriceWitness := [
  ⟨142, 2, 6, 6, 30⟩,
  ⟨142, 4, 6, 8, 28⟩,
  ⟨142, 8, 6, 6, 30⟩,
  ⟨142, 10, 6, 8, 44⟩,
  ⟨142, 128, 6, 6, 30⟩,
  ⟨142, 130, 6, 6, 42⟩,
  ⟨142, 132, 6, 8, 42⟩,
  ⟨142, 136, 6, 6, 44⟩,
  ⟨142, 138, 6, 8, 46⟩,
  ⟨143, 1, 6, 4, 34⟩,
  ⟨143, 2, 6, 6, 34⟩,
  ⟨143, 4, 6, 6, 34⟩,
  ⟨143, 5, 6, 6, 54⟩,
  ⟨143, 8, 6, 6, 34⟩,
  ⟨143, 9, 6, 6, 52⟩,
  ⟨143, 10, 4, 8, 54⟩,
  ⟨143, 128, 6, 4, 32⟩,
  ⟨143, 129, 6, 6, 52⟩,
  ⟨143, 130, 6, 6, 52⟩,
  ⟨143, 132, 6, 6, 52⟩,
  ⟨143, 133, 6, 8, 62⟩,
  ⟨143, 136, 6, 6, 52⟩,
  ⟨143, 137, 6, 6, 60⟩,
  ⟨143, 138, 4, 8, 62⟩,
  ⟨144, 16, 8, 8, 16⟩,
  ⟨144, 128, 8, 8, 16⟩,
  ⟨144, 144, 0, 8, 16⟩,
  ⟨145, 1, 8, 6, 22⟩,
  ⟨145, 16, 6, 8, 22⟩,
  ⟨145, 17, 6, 8, 30⟩,
  ⟨145, 128, 6, 6, 24⟩,
  ⟨145, 129, 6, 8, 32⟩,
  ⟨145, 144, 6, 8, 28⟩,
  ⟨145, 145, 0, 8, 24⟩,
  ⟨146, 2, 8, 8, 24⟩,
  ⟨146, 16, 8, 8, 24⟩,
  ⟨146, 18, 6, 8, 32⟩,
  ⟨146, 128, 8, 8, 24⟩,
  ⟨146, 130, 6, 8, 32⟩,
  ⟨146, 144, 6, 8, 32⟩,
  ⟨146, 146, 0, 8, 24⟩,
  ⟨147, 1, 6, 6, 30⟩,
  ⟨147, 2, 6, 8, 28⟩,
  ⟨147, 16, 6, 6, 30⟩,
  ⟨147, 17, 6, 6, 44⟩,
  ⟨147, 18, 6, 8, 40⟩,
  ⟨147, 128, 6, 6, 30⟩,
  ⟨147, 129, 6, 6, 46⟩,
  ⟨147, 130, 6, 8, 42⟩,
  ⟨147, 144, 6, 6, 42⟩,
  ⟨147, 145, 6, 8, 46⟩,
  ⟨147, 146, 6, 8, 42⟩,
  ⟨148, 4, 8, 6, 22⟩,
  ⟨148, 16, 6, 6, 24⟩,
  ⟨148, 20, 6, 8, 32⟩,
  ⟨148, 128, 6, 8, 22⟩,
  ⟨148, 132, 6, 8, 30⟩,
  ⟨148, 144, 6, 8, 28⟩,
  ⟨148, 148, 0, 8, 24⟩,
  ⟨149, 1, 6, 6, 28⟩,
  ⟨149, 4, 6, 6, 28⟩,
  ⟨149, 5, 6, 6, 40⟩,
  ⟨149, 16, 6, 6, 28⟩,
  ⟨149, 17, 6, 6, 40⟩,
  ⟨149, 20, 6, 6, 42⟩,
  ⟨149, 21, 6, 6, 44⟩,
  ⟨149, 128, 6, 6, 28⟩,
  ⟨149, 129, 6, 6, 42⟩,
  ⟨149, 132, 6, 6, 40⟩,
  ⟨149, 133, 6, 6, 44⟩,
  ⟨149, 144, 4, 6, 40⟩,
  ⟨149, 145, 4, 6, 40⟩,
  ⟨149, 148, 4, 6, 40⟩,
  ⟨149, 149, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L9Range142Keys : erdos1011PriceS9A4L9Range142Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range142Domain 142 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range142Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range142Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range142 {R J : Nat}
    (hR : 142 ≤ R ∧ R < 150) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range142Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range142Keys erdos1011PriceS9A4L9Range142Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range142
