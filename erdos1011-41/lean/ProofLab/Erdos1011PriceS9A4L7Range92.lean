import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range92Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range92Table : List Erdos1011PriceWitness := [
  ⟨92, 4, 8, 8, 32⟩,
  ⟨92, 8, 8, 8, 32⟩,
  ⟨92, 16, 8, 8, 32⟩,
  ⟨92, 20, 8, 8, 48⟩,
  ⟨92, 64, 8, 6, 32⟩,
  ⟨92, 68, 8, 8, 48⟩,
  ⟨92, 72, 8, 8, 48⟩,
  ⟨92, 80, 8, 8, 48⟩,
  ⟨92, 84, 8, 8, 48⟩,
  ⟨93, 1, 8, 6, 40⟩,
  ⟨93, 4, 8, 6, 40⟩,
  ⟨93, 5, 6, 8, 64⟩,
  ⟨93, 8, 6, 8, 40⟩,
  ⟨93, 9, 6, 8, 58⟩,
  ⟨93, 16, 8, 6, 40⟩,
  ⟨93, 17, 6, 8, 64⟩,
  ⟨93, 20, 6, 8, 64⟩,
  ⟨93, 21, 6, 8, 70⟩,
  ⟨93, 64, 8, 6, 40⟩,
  ⟨93, 68, 6, 8, 64⟩,
  ⟨93, 72, 6, 8, 58⟩,
  ⟨93, 80, 6, 8, 64⟩,
  ⟨93, 84, 6, 8, 70⟩,
  ⟨94, 2, 8, 6, 40⟩,
  ⟨94, 4, 8, 8, 40⟩,
  ⟨94, 8, 8, 8, 40⟩,
  ⟨94, 10, 6, 8, 62⟩,
  ⟨94, 16, 8, 6, 40⟩,
  ⟨94, 18, 8, 8, 64⟩,
  ⟨94, 20, 6, 8, 62⟩,
  ⟨94, 64, 8, 4, 38⟩,
  ⟨94, 66, 8, 6, 64⟩,
  ⟨94, 68, 6, 8, 64⟩,
  ⟨94, 72, 6, 8, 64⟩,
  ⟨94, 74, 6, 8, 70⟩,
  ⟨94, 80, 8, 6, 64⟩,
  ⟨94, 82, 8, 8, 72⟩,
  ⟨94, 84, 6, 8, 70⟩,
  ⟨95, 1, 6, 6, 44⟩,
  ⟨95, 2, 6, 6, 44⟩,
  ⟨95, 4, 6, 6, 44⟩,
  ⟨95, 5, 6, 8, 68⟩,
  ⟨95, 8, 6, 6, 44⟩,
  ⟨95, 9, 6, 8, 68⟩,
  ⟨95, 10, 6, 8, 68⟩,
  ⟨95, 16, 6, 4, 44⟩,
  ⟨95, 17, 6, 6, 70⟩,
  ⟨95, 18, 6, 6, 70⟩,
  ⟨95, 20, 6, 6, 70⟩,
  ⟨95, 21, 4, 8, 82⟩,
  ⟨95, 64, 6, 4, 44⟩,
  ⟨95, 66, 6, 6, 70⟩,
  ⟨95, 68, 6, 6, 70⟩,
  ⟨95, 72, 6, 6, 70⟩,
  ⟨95, 74, 4, 8, 82⟩,
  ⟨95, 80, 6, 6, 70⟩,
  ⟨95, 82, 6, 8, 84⟩,
  ⟨95, 84, 6, 8, 84⟩,
  ⟨96, 32, 8, 8, 16⟩,
  ⟨96, 64, 8, 8, 16⟩,
  ⟨97, 1, 8, 8, 24⟩,
  ⟨97, 32, 8, 8, 24⟩,
  ⟨97, 33, 8, 8, 32⟩,
  ⟨97, 64, 8, 8, 24⟩,
  ⟨98, 2, 8, 8, 24⟩,
  ⟨98, 32, 8, 8, 24⟩,
  ⟨98, 34, 8, 8, 32⟩,
  ⟨98, 64, 8, 8, 24⟩,
  ⟨98, 66, 8, 8, 32⟩,
  ⟨99, 1, 8, 8, 32⟩,
  ⟨99, 2, 8, 8, 32⟩,
  ⟨99, 32, 8, 8, 32⟩,
  ⟨99, 33, 8, 8, 48⟩,
  ⟨99, 34, 8, 8, 48⟩,
  ⟨99, 64, 8, 8, 32⟩,
  ⟨99, 66, 8, 8, 48⟩]

theorem erdos1011PriceS9A4L7Range92Keys : erdos1011PriceS9A4L7Range92Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range92Domain 92 8 := by decide +kernel

theorem erdos1011PriceS9A4L7Range92Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range92Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range92 {R J : Nat}
    (hR : 92 ≤ R ∧ R < 100) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range92Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range92Keys erdos1011PriceS9A4L7Range92Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range92
