import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range44Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range44Table : List Erdos1011PriceWitness := [
  ⟨44, 4, 6, 8, 22⟩,
  ⟨44, 8, 8, 6, 24⟩,
  ⟨44, 32, 8, 6, 22⟩,
  ⟨44, 36, 6, 8, 30⟩,
  ⟨44, 40, 8, 8, 32⟩,
  ⟨45, 1, 6, 6, 28⟩,
  ⟨45, 4, 6, 6, 28⟩,
  ⟨45, 5, 6, 8, 42⟩,
  ⟨45, 8, 6, 6, 28⟩,
  ⟨45, 9, 6, 6, 40⟩,
  ⟨45, 32, 6, 6, 28⟩,
  ⟨45, 33, 6, 6, 40⟩,
  ⟨45, 36, 6, 6, 40⟩,
  ⟨45, 37, 6, 8, 44⟩,
  ⟨45, 40, 6, 8, 42⟩,
  ⟨45, 41, 6, 8, 44⟩,
  ⟨46, 2, 6, 6, 32⟩,
  ⟨46, 4, 6, 8, 28⟩,
  ⟨46, 8, 8, 6, 30⟩,
  ⟨46, 10, 6, 6, 46⟩,
  ⟨46, 32, 8, 4, 30⟩,
  ⟨46, 34, 6, 6, 44⟩,
  ⟨46, 36, 6, 8, 42⟩,
  ⟨46, 40, 6, 6, 46⟩,
  ⟨46, 42, 6, 8, 48⟩,
  ⟨47, 1, 6, 6, 34⟩,
  ⟨47, 2, 6, 6, 34⟩,
  ⟨47, 4, 6, 6, 34⟩,
  ⟨47, 5, 4, 8, 54⟩,
  ⟨47, 8, 6, 4, 34⟩,
  ⟨47, 9, 6, 6, 52⟩,
  ⟨47, 10, 6, 6, 54⟩,
  ⟨47, 32, 6, 4, 32⟩,
  ⟨47, 33, 6, 6, 52⟩,
  ⟨47, 34, 6, 6, 52⟩,
  ⟨47, 36, 6, 6, 52⟩,
  ⟨47, 37, 4, 8, 62⟩,
  ⟨47, 40, 6, 6, 52⟩,
  ⟨47, 41, 6, 6, 60⟩,
  ⟨47, 42, 6, 8, 62⟩,
  ⟨48, 16, 8, 8, 16⟩,
  ⟨48, 32, 8, 8, 16⟩,
  ⟨49, 1, 8, 6, 22⟩,
  ⟨49, 16, 6, 8, 24⟩,
  ⟨49, 17, 6, 8, 32⟩,
  ⟨49, 32, 6, 8, 24⟩,
  ⟨49, 33, 6, 8, 32⟩,
  ⟨50, 2, 8, 6, 24⟩,
  ⟨50, 16, 8, 8, 24⟩,
  ⟨50, 18, 6, 8, 32⟩,
  ⟨50, 32, 8, 8, 24⟩,
  ⟨50, 34, 8, 8, 32⟩,
  ⟨51, 1, 6, 6, 28⟩,
  ⟨51, 2, 6, 6, 28⟩,
  ⟨51, 16, 6, 6, 28⟩,
  ⟨51, 17, 6, 8, 42⟩,
  ⟨51, 18, 6, 8, 40⟩,
  ⟨51, 32, 6, 6, 28⟩,
  ⟨51, 33, 6, 6, 44⟩,
  ⟨51, 34, 6, 8, 42⟩,
  ⟨52, 4, 8, 6, 22⟩,
  ⟨52, 16, 8, 6, 24⟩,
  ⟨52, 20, 8, 8, 32⟩,
  ⟨52, 32, 6, 8, 22⟩,
  ⟨52, 36, 6, 8, 30⟩,
  ⟨53, 1, 6, 6, 30⟩,
  ⟨53, 4, 6, 4, 30⟩,
  ⟨53, 5, 6, 6, 42⟩,
  ⟨53, 16, 6, 6, 30⟩,
  ⟨53, 17, 6, 6, 42⟩,
  ⟨53, 20, 6, 6, 44⟩,
  ⟨53, 21, 6, 8, 46⟩,
  ⟨53, 32, 6, 8, 28⟩,
  ⟨53, 33, 6, 8, 42⟩,
  ⟨53, 36, 6, 6, 42⟩,
  ⟨53, 37, 6, 8, 44⟩]

theorem erdos1011PriceS9A4L9Range44Keys : erdos1011PriceS9A4L9Range44Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range44Domain 44 10 := by decide +kernel

theorem erdos1011PriceS9A4L9Range44Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range44Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range44 {R J : Nat}
    (hR : 44 ≤ R ∧ R < 54) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range44Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range44Keys erdos1011PriceS9A4L9Range44Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range44
