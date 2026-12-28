import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range103Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range103Table : List Erdos1011PriceWitness := [
  ⟨103, 1, 6, 6, 30⟩,
  ⟨103, 2, 6, 6, 30⟩,
  ⟨103, 4, 6, 6, 30⟩,
  ⟨103, 5, 6, 6, 50⟩,
  ⟨103, 32, 6, 6, 30⟩,
  ⟨103, 33, 6, 6, 50⟩,
  ⟨103, 34, 4, 6, 52⟩,
  ⟨103, 36, 6, 6, 48⟩,
  ⟨103, 37, 4, 6, 60⟩,
  ⟨103, 64, 6, 6, 30⟩,
  ⟨103, 65, 6, 6, 48⟩,
  ⟨103, 66, 4, 6, 52⟩,
  ⟨103, 68, 6, 6, 50⟩,
  ⟨103, 69, 4, 6, 60⟩,
  ⟨104, 8, 8, 6, 22⟩,
  ⟨104, 32, 8, 6, 24⟩,
  ⟨104, 40, 8, 8, 32⟩,
  ⟨104, 64, 6, 8, 22⟩,
  ⟨104, 72, 6, 8, 30⟩,
  ⟨105, 1, 6, 6, 30⟩,
  ⟨105, 8, 6, 6, 30⟩,
  ⟨105, 9, 6, 6, 42⟩,
  ⟨105, 32, 6, 6, 30⟩,
  ⟨105, 33, 6, 6, 44⟩,
  ⟨105, 40, 6, 6, 46⟩,
  ⟨105, 41, 6, 8, 46⟩,
  ⟨105, 64, 6, 8, 28⟩,
  ⟨105, 65, 6, 8, 40⟩,
  ⟨105, 72, 6, 8, 42⟩,
  ⟨105, 73, 6, 8, 42⟩,
  ⟨106, 2, 6, 6, 30⟩,
  ⟨106, 8, 6, 4, 30⟩,
  ⟨106, 10, 6, 6, 42⟩,
  ⟨106, 32, 6, 6, 30⟩,
  ⟨106, 34, 6, 6, 42⟩,
  ⟨106, 40, 6, 6, 44⟩,
  ⟨106, 42, 6, 8, 46⟩,
  ⟨106, 64, 6, 8, 28⟩,
  ⟨106, 66, 6, 8, 42⟩,
  ⟨106, 72, 6, 6, 42⟩,
  ⟨106, 74, 6, 8, 44⟩,
  ⟨107, 1, 6, 6, 34⟩,
  ⟨107, 2, 6, 6, 34⟩,
  ⟨107, 8, 6, 4, 32⟩,
  ⟨107, 9, 6, 6, 52⟩,
  ⟨107, 10, 6, 6, 52⟩,
  ⟨107, 32, 6, 6, 34⟩,
  ⟨107, 33, 4, 6, 54⟩,
  ⟨107, 34, 6, 6, 52⟩,
  ⟨107, 40, 6, 6, 52⟩,
  ⟨107, 41, 4, 6, 62⟩,
  ⟨107, 42, 6, 6, 62⟩,
  ⟨107, 64, 6, 6, 34⟩,
  ⟨107, 65, 4, 8, 48⟩,
  ⟨107, 66, 4, 6, 54⟩,
  ⟨107, 72, 6, 6, 52⟩,
  ⟨107, 73, 4, 6, 56⟩,
  ⟨107, 74, 4, 6, 62⟩,
  ⟨108, 4, 6, 6, 28⟩,
  ⟨108, 8, 6, 6, 28⟩,
  ⟨108, 32, 6, 6, 28⟩,
  ⟨108, 36, 6, 6, 42⟩,
  ⟨108, 40, 6, 8, 44⟩,
  ⟨108, 64, 6, 6, 28⟩,
  ⟨108, 68, 6, 8, 40⟩,
  ⟨108, 72, 6, 6, 42⟩]

theorem erdos1011PriceS9A4L9Range103Keys : erdos1011PriceS9A4L9Range103Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range103Domain 103 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range103Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range103Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range103 {R J : Nat}
    (hR : 103 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range103Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range103Keys erdos1011PriceS9A4L9Range103Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range103
