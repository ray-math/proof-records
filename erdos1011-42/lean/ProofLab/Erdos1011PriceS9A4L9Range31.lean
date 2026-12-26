import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range31Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range31Table : List Erdos1011PriceWitness := [
  ⟨31, 1, 6, 4, 30⟩,
  ⟨31, 2, 6, 6, 30⟩,
  ⟨31, 4, 6, 6, 30⟩,
  ⟨31, 5, 6, 6, 50⟩,
  ⟨31, 8, 6, 6, 30⟩,
  ⟨31, 9, 6, 6, 50⟩,
  ⟨31, 10, 4, 8, 50⟩,
  ⟨31, 16, 6, 4, 30⟩,
  ⟨31, 17, 6, 6, 48⟩,
  ⟨31, 18, 6, 6, 50⟩,
  ⟨31, 20, 6, 6, 50⟩,
  ⟨31, 21, 4, 8, 60⟩,
  ⟨32, 32, 0, 8, 8⟩,
  ⟨33, 1, 8, 8, 16⟩,
  ⟨33, 32, 8, 8, 16⟩,
  ⟨33, 33, 0, 8, 16⟩,
  ⟨34, 2, 8, 8, 16⟩,
  ⟨34, 32, 8, 8, 16⟩,
  ⟨34, 34, 0, 8, 16⟩,
  ⟨35, 1, 6, 8, 24⟩,
  ⟨35, 2, 6, 8, 24⟩,
  ⟨35, 32, 8, 6, 22⟩,
  ⟨35, 33, 6, 8, 32⟩,
  ⟨35, 34, 6, 8, 32⟩,
  ⟨36, 4, 8, 8, 16⟩,
  ⟨36, 32, 8, 8, 16⟩,
  ⟨36, 36, 0, 8, 16⟩,
  ⟨37, 1, 8, 6, 22⟩,
  ⟨37, 4, 6, 6, 24⟩,
  ⟨37, 5, 6, 8, 32⟩,
  ⟨37, 32, 6, 8, 22⟩,
  ⟨37, 33, 6, 8, 30⟩,
  ⟨37, 36, 6, 8, 28⟩,
  ⟨37, 37, 0, 8, 24⟩,
  ⟨38, 2, 8, 8, 24⟩,
  ⟨38, 4, 8, 8, 24⟩,
  ⟨38, 32, 8, 6, 24⟩,
  ⟨38, 34, 8, 8, 32⟩,
  ⟨38, 36, 6, 8, 32⟩,
  ⟨39, 1, 6, 6, 30⟩,
  ⟨39, 2, 6, 8, 28⟩,
  ⟨39, 4, 6, 6, 30⟩,
  ⟨39, 5, 6, 8, 44⟩,
  ⟨39, 32, 6, 6, 30⟩,
  ⟨39, 33, 6, 6, 44⟩,
  ⟨39, 34, 6, 8, 42⟩,
  ⟨39, 36, 6, 6, 42⟩,
  ⟨39, 37, 6, 8, 46⟩,
  ⟨40, 8, 6, 6, 16⟩,
  ⟨40, 32, 6, 6, 16⟩,
  ⟨40, 40, 0, 8, 16⟩,
  ⟨41, 1, 6, 8, 22⟩,
  ⟨41, 8, 6, 6, 24⟩,
  ⟨41, 9, 6, 8, 28⟩,
  ⟨41, 32, 8, 6, 22⟩,
  ⟨41, 33, 6, 8, 30⟩,
  ⟨41, 40, 6, 8, 32⟩,
  ⟨41, 41, 0, 8, 24⟩,
  ⟨42, 2, 6, 6, 22⟩,
  ⟨42, 8, 6, 6, 22⟩,
  ⟨42, 10, 6, 6, 30⟩,
  ⟨42, 32, 6, 6, 22⟩,
  ⟨42, 34, 6, 6, 28⟩,
  ⟨42, 40, 6, 6, 30⟩,
  ⟨42, 42, 0, 8, 24⟩,
  ⟨43, 1, 6, 8, 28⟩,
  ⟨43, 2, 6, 6, 30⟩,
  ⟨43, 8, 6, 4, 30⟩,
  ⟨43, 9, 6, 6, 42⟩,
  ⟨43, 10, 6, 6, 44⟩,
  ⟨43, 32, 6, 6, 30⟩,
  ⟨43, 33, 6, 8, 42⟩,
  ⟨43, 34, 6, 6, 42⟩,
  ⟨43, 40, 6, 6, 42⟩,
  ⟨43, 41, 6, 8, 44⟩,
  ⟨43, 42, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L9Range31Keys : erdos1011PriceS9A4L9Range31Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range31Domain 31 13 := by decide +kernel

theorem erdos1011PriceS9A4L9Range31Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range31Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range31 {R J : Nat}
    (hR : 31 ≤ R ∧ R < 44) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range31Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range31Keys erdos1011PriceS9A4L9Range31Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range31
