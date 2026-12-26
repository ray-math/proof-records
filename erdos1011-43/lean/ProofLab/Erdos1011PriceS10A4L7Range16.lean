import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range16Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range16Table : List Erdos1011PriceWitness := [
  ⟨16, 16, 0, 8, 8⟩,
  ⟨17, 1, 8, 8, 16⟩,
  ⟨17, 16, 8, 8, 16⟩,
  ⟨17, 17, 0, 8, 16⟩,
  ⟨18, 2, 8, 8, 16⟩,
  ⟨18, 16, 8, 8, 16⟩,
  ⟨18, 18, 0, 8, 16⟩,
  ⟨19, 1, 8, 8, 24⟩,
  ⟨19, 2, 8, 8, 24⟩,
  ⟨19, 16, 8, 8, 24⟩,
  ⟨19, 17, 8, 8, 32⟩,
  ⟨19, 18, 8, 8, 32⟩,
  ⟨20, 4, 8, 8, 16⟩,
  ⟨20, 16, 8, 8, 16⟩,
  ⟨20, 20, 0, 8, 16⟩,
  ⟨21, 1, 8, 8, 24⟩,
  ⟨21, 4, 8, 8, 24⟩,
  ⟨21, 5, 8, 8, 32⟩,
  ⟨21, 16, 8, 8, 24⟩,
  ⟨21, 17, 8, 8, 32⟩,
  ⟨21, 20, 8, 8, 32⟩,
  ⟨21, 21, 0, 8, 24⟩,
  ⟨22, 2, 8, 8, 24⟩,
  ⟨22, 4, 8, 8, 24⟩,
  ⟨22, 16, 8, 8, 24⟩,
  ⟨22, 18, 8, 8, 32⟩,
  ⟨22, 20, 8, 8, 32⟩,
  ⟨23, 1, 8, 8, 32⟩,
  ⟨23, 2, 8, 8, 32⟩,
  ⟨23, 4, 8, 8, 32⟩,
  ⟨23, 5, 8, 8, 48⟩,
  ⟨23, 16, 8, 8, 32⟩,
  ⟨23, 17, 8, 8, 48⟩,
  ⟨23, 18, 8, 8, 48⟩,
  ⟨23, 20, 8, 8, 48⟩,
  ⟨23, 21, 8, 8, 48⟩,
  ⟨24, 8, 8, 8, 16⟩,
  ⟨24, 16, 8, 8, 16⟩,
  ⟨25, 1, 8, 8, 24⟩,
  ⟨25, 8, 8, 8, 24⟩,
  ⟨25, 9, 8, 8, 32⟩,
  ⟨25, 16, 8, 8, 24⟩,
  ⟨25, 17, 8, 8, 32⟩,
  ⟨26, 2, 8, 8, 24⟩,
  ⟨26, 8, 8, 8, 24⟩,
  ⟨26, 10, 8, 8, 32⟩,
  ⟨26, 16, 8, 8, 24⟩,
  ⟨26, 18, 8, 8, 32⟩,
  ⟨27, 1, 8, 8, 32⟩,
  ⟨27, 2, 8, 8, 32⟩,
  ⟨27, 8, 8, 8, 32⟩,
  ⟨27, 9, 8, 8, 48⟩,
  ⟨27, 10, 8, 8, 48⟩,
  ⟨27, 16, 8, 8, 32⟩,
  ⟨27, 17, 8, 8, 48⟩,
  ⟨27, 18, 8, 8, 48⟩,
  ⟨28, 4, 8, 8, 24⟩,
  ⟨28, 8, 8, 8, 24⟩,
  ⟨28, 16, 8, 8, 24⟩,
  ⟨28, 20, 8, 8, 32⟩,
  ⟨29, 1, 8, 8, 32⟩,
  ⟨29, 4, 8, 8, 32⟩,
  ⟨29, 5, 8, 8, 48⟩,
  ⟨29, 8, 8, 8, 32⟩,
  ⟨29, 9, 8, 8, 48⟩,
  ⟨29, 16, 8, 8, 32⟩,
  ⟨29, 17, 8, 8, 48⟩,
  ⟨29, 20, 8, 8, 48⟩,
  ⟨29, 21, 8, 8, 48⟩,
  ⟨30, 2, 8, 8, 32⟩,
  ⟨30, 4, 8, 8, 32⟩,
  ⟨30, 8, 8, 8, 32⟩,
  ⟨30, 10, 8, 8, 48⟩,
  ⟨30, 16, 8, 8, 32⟩,
  ⟨30, 18, 8, 8, 48⟩,
  ⟨30, 20, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range16Keys : erdos1011PriceS10A4L7Range16Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range16Domain 16 15 := by decide +kernel

theorem erdos1011PriceS10A4L7Range16Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range16Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range16 {R J : Nat}
    (hR : 16 ≤ R ∧ R < 31) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range16Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range16Keys erdos1011PriceS10A4L7Range16Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range16
