import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range108Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range108Table : List Erdos1011PriceWitness := [
  ⟨108, 4, 8, 8, 32⟩,
  ⟨108, 8, 8, 8, 32⟩,
  ⟨108, 32, 8, 8, 32⟩,
  ⟨108, 36, 8, 8, 48⟩,
  ⟨108, 40, 8, 8, 48⟩,
  ⟨108, 64, 8, 8, 32⟩,
  ⟨108, 68, 6, 8, 48⟩,
  ⟨108, 72, 8, 8, 48⟩,
  ⟨109, 1, 8, 6, 40⟩,
  ⟨109, 4, 8, 6, 40⟩,
  ⟨109, 5, 6, 8, 64⟩,
  ⟨109, 8, 8, 6, 40⟩,
  ⟨109, 9, 6, 8, 64⟩,
  ⟨109, 32, 8, 6, 40⟩,
  ⟨109, 33, 6, 8, 64⟩,
  ⟨109, 36, 6, 8, 64⟩,
  ⟨109, 37, 6, 8, 70⟩,
  ⟨109, 40, 6, 8, 64⟩,
  ⟨109, 41, 6, 8, 70⟩,
  ⟨109, 64, 6, 8, 40⟩,
  ⟨109, 68, 6, 8, 58⟩,
  ⟨109, 72, 6, 8, 58⟩,
  ⟨110, 2, 8, 6, 40⟩,
  ⟨110, 4, 6, 8, 40⟩,
  ⟨110, 8, 8, 6, 40⟩,
  ⟨110, 10, 6, 8, 64⟩,
  ⟨110, 32, 8, 6, 40⟩,
  ⟨110, 34, 6, 8, 64⟩,
  ⟨110, 36, 6, 8, 58⟩,
  ⟨110, 40, 6, 8, 64⟩,
  ⟨110, 42, 6, 8, 70⟩,
  ⟨110, 64, 8, 6, 40⟩,
  ⟨110, 66, 6, 8, 64⟩,
  ⟨110, 68, 6, 8, 58⟩,
  ⟨110, 72, 6, 8, 64⟩,
  ⟨110, 74, 6, 8, 70⟩,
  ⟨111, 1, 6, 6, 44⟩,
  ⟨111, 2, 6, 6, 44⟩,
  ⟨111, 4, 6, 6, 44⟩,
  ⟨111, 5, 6, 8, 68⟩,
  ⟨111, 8, 6, 4, 44⟩,
  ⟨111, 9, 6, 6, 70⟩,
  ⟨111, 10, 6, 6, 70⟩,
  ⟨111, 32, 6, 4, 44⟩,
  ⟨111, 33, 6, 6, 70⟩,
  ⟨111, 34, 6, 6, 70⟩,
  ⟨111, 36, 6, 6, 70⟩,
  ⟨111, 37, 4, 8, 82⟩,
  ⟨111, 40, 6, 6, 70⟩,
  ⟨111, 41, 6, 8, 84⟩,
  ⟨111, 42, 6, 8, 84⟩,
  ⟨111, 64, 6, 6, 44⟩,
  ⟨111, 66, 6, 8, 68⟩,
  ⟨111, 68, 6, 8, 68⟩,
  ⟨111, 72, 6, 6, 70⟩,
  ⟨111, 74, 4, 8, 82⟩,
  ⟨112, 16, 8, 8, 24⟩,
  ⟨112, 32, 8, 8, 24⟩,
  ⟨112, 64, 8, 8, 24⟩,
  ⟨112, 80, 8, 8, 32⟩,
  ⟨113, 1, 8, 8, 32⟩,
  ⟨113, 16, 8, 8, 32⟩,
  ⟨113, 17, 8, 8, 48⟩,
  ⟨113, 32, 8, 8, 32⟩,
  ⟨113, 33, 8, 8, 48⟩,
  ⟨113, 64, 8, 8, 32⟩,
  ⟨113, 80, 8, 8, 48⟩,
  ⟨114, 2, 8, 6, 32⟩,
  ⟨114, 16, 8, 8, 32⟩,
  ⟨114, 18, 8, 8, 48⟩,
  ⟨114, 32, 8, 8, 32⟩,
  ⟨114, 34, 8, 8, 48⟩,
  ⟨114, 64, 8, 8, 32⟩,
  ⟨114, 66, 8, 8, 48⟩,
  ⟨114, 80, 8, 8, 48⟩,
  ⟨114, 82, 8, 8, 48⟩]

theorem erdos1011PriceS9A4L7Range108Keys : erdos1011PriceS9A4L7Range108Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range108Domain 108 7 := by decide +kernel

theorem erdos1011PriceS9A4L7Range108Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range108Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range108 {R J : Nat}
    (hR : 108 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range108Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range108Keys erdos1011PriceS9A4L7Range108Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range108
