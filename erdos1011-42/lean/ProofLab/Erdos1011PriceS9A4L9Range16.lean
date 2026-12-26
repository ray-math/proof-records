import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range16Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 8, 8⟩,
  ⟨17, 1, 8, 8, 16⟩,
  ⟨17, 16, 8, 8, 16⟩,
  ⟨17, 17, 0, 8, 16⟩,
  ⟨18, 2, 8, 8, 16⟩,
  ⟨18, 16, 8, 8, 16⟩,
  ⟨18, 18, 0, 8, 16⟩,
  ⟨19, 1, 8, 8, 24⟩,
  ⟨19, 2, 8, 8, 24⟩,
  ⟨19, 16, 8, 6, 24⟩,
  ⟨19, 17, 8, 8, 32⟩,
  ⟨19, 18, 6, 8, 32⟩,
  ⟨20, 4, 6, 6, 16⟩,
  ⟨20, 16, 6, 6, 16⟩,
  ⟨20, 20, 0, 8, 16⟩,
  ⟨21, 1, 6, 6, 22⟩,
  ⟨21, 4, 6, 6, 22⟩,
  ⟨21, 5, 6, 6, 30⟩,
  ⟨21, 16, 6, 6, 22⟩,
  ⟨21, 17, 6, 6, 28⟩,
  ⟨21, 20, 6, 6, 30⟩,
  ⟨21, 21, 0, 8, 24⟩,
  ⟨22, 2, 6, 8, 22⟩,
  ⟨22, 4, 8, 6, 24⟩,
  ⟨22, 16, 8, 6, 22⟩,
  ⟨22, 18, 6, 8, 30⟩,
  ⟨22, 20, 8, 8, 32⟩,
  ⟨23, 1, 6, 6, 32⟩,
  ⟨23, 2, 6, 8, 28⟩,
  ⟨23, 4, 8, 6, 30⟩,
  ⟨23, 5, 6, 6, 46⟩,
  ⟨23, 16, 8, 4, 30⟩,
  ⟨23, 17, 6, 6, 44⟩,
  ⟨23, 18, 6, 8, 42⟩,
  ⟨23, 20, 6, 6, 46⟩,
  ⟨23, 21, 6, 8, 48⟩,
  ⟨24, 8, 8, 8, 16⟩,
  ⟨24, 16, 8, 8, 16⟩,
  ⟨25, 1, 8, 6, 24⟩,
  ⟨25, 8, 8, 8, 24⟩,
  ⟨25, 9, 6, 8, 32⟩,
  ⟨25, 16, 8, 8, 24⟩,
  ⟨25, 17, 8, 8, 32⟩,
  ⟨26, 2, 8, 6, 22⟩,
  ⟨26, 8, 8, 6, 24⟩,
  ⟨26, 10, 8, 8, 32⟩,
  ⟨26, 16, 6, 8, 22⟩,
  ⟨26, 18, 6, 8, 30⟩,
  ⟨27, 1, 6, 6, 28⟩,
  ⟨27, 2, 6, 6, 28⟩,
  ⟨27, 8, 6, 6, 28⟩,
  ⟨27, 9, 6, 6, 42⟩,
  ⟨27, 10, 6, 8, 44⟩,
  ⟨27, 16, 6, 6, 28⟩,
  ⟨27, 17, 6, 8, 40⟩,
  ⟨27, 18, 6, 6, 42⟩,
  ⟨28, 4, 8, 6, 24⟩,
  ⟨28, 8, 6, 8, 24⟩,
  ⟨28, 16, 8, 6, 24⟩,
  ⟨28, 20, 8, 8, 32⟩,
  ⟨29, 1, 8, 4, 30⟩,
  ⟨29, 4, 8, 6, 30⟩,
  ⟨29, 5, 6, 6, 46⟩,
  ⟨29, 8, 6, 8, 28⟩,
  ⟨29, 9, 6, 8, 42⟩,
  ⟨29, 16, 6, 6, 32⟩,
  ⟨29, 17, 6, 6, 44⟩,
  ⟨29, 20, 6, 6, 46⟩,
  ⟨29, 21, 6, 8, 48⟩,
  ⟨30, 2, 6, 6, 28⟩,
  ⟨30, 4, 6, 6, 28⟩,
  ⟨30, 8, 6, 6, 28⟩,
  ⟨30, 10, 6, 8, 42⟩,
  ⟨30, 16, 6, 6, 28⟩,
  ⟨30, 18, 6, 6, 42⟩,
  ⟨30, 20, 6, 8, 42⟩]

theorem erdos1011PriceS9A4L9Range16Keys : erdos1011PriceS9A4L9Range16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range16Domain 16 15 := by decide +kernel

theorem erdos1011PriceS9A4L9Range16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range16Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 31) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range16Keys erdos1011PriceS9A4L9Range16Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range16
