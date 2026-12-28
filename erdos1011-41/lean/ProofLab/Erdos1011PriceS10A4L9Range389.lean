import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range389Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range389Table : List Erdos1011PriceWitness := [
  ⟨389, 1, 8, 8, 32⟩,
  ⟨389, 4, 8, 6, 32⟩,
  ⟨389, 5, 8, 8, 48⟩,
  ⟨389, 128, 8, 8, 32⟩,
  ⟨389, 129, 8, 8, 48⟩,
  ⟨389, 132, 8, 8, 48⟩,
  ⟨389, 133, 8, 8, 48⟩,
  ⟨389, 256, 8, 8, 32⟩,
  ⟨389, 260, 8, 8, 48⟩,
  ⟨390, 2, 8, 8, 32⟩,
  ⟨390, 4, 8, 8, 32⟩,
  ⟨390, 128, 8, 8, 32⟩,
  ⟨390, 130, 8, 8, 48⟩,
  ⟨390, 132, 8, 8, 48⟩,
  ⟨390, 256, 8, 8, 32⟩,
  ⟨390, 258, 8, 8, 48⟩,
  ⟨390, 260, 8, 8, 48⟩,
  ⟨391, 1, 8, 8, 40⟩,
  ⟨391, 2, 8, 8, 40⟩,
  ⟨391, 4, 8, 6, 40⟩,
  ⟨391, 5, 8, 8, 64⟩,
  ⟨391, 128, 8, 6, 40⟩,
  ⟨391, 129, 8, 8, 64⟩,
  ⟨391, 130, 8, 8, 64⟩,
  ⟨391, 132, 8, 8, 64⟩,
  ⟨391, 133, 6, 8, 72⟩,
  ⟨391, 256, 8, 8, 40⟩,
  ⟨391, 258, 6, 8, 62⟩,
  ⟨391, 260, 8, 8, 64⟩,
  ⟨392, 8, 8, 8, 24⟩,
  ⟨392, 128, 8, 8, 24⟩,
  ⟨392, 136, 8, 8, 32⟩,
  ⟨392, 256, 8, 8, 24⟩,
  ⟨392, 264, 8, 8, 32⟩,
  ⟨393, 1, 8, 8, 32⟩,
  ⟨393, 8, 8, 8, 32⟩,
  ⟨393, 9, 8, 8, 48⟩,
  ⟨393, 128, 8, 8, 32⟩,
  ⟨393, 129, 8, 8, 48⟩,
  ⟨393, 136, 8, 8, 48⟩,
  ⟨393, 137, 8, 8, 48⟩,
  ⟨393, 256, 8, 8, 32⟩,
  ⟨393, 264, 8, 8, 48⟩,
  ⟨394, 2, 8, 6, 32⟩,
  ⟨394, 8, 8, 8, 32⟩,
  ⟨394, 10, 8, 8, 48⟩,
  ⟨394, 128, 8, 8, 32⟩,
  ⟨394, 130, 8, 8, 48⟩,
  ⟨394, 136, 8, 8, 48⟩,
  ⟨394, 138, 8, 8, 48⟩,
  ⟨394, 256, 8, 8, 32⟩,
  ⟨394, 258, 8, 8, 48⟩,
  ⟨394, 264, 8, 8, 48⟩,
  ⟨394, 266, 8, 8, 48⟩,
  ⟨395, 1, 8, 8, 40⟩,
  ⟨395, 2, 8, 6, 40⟩,
  ⟨395, 8, 8, 6, 38⟩,
  ⟨395, 9, 8, 8, 64⟩,
  ⟨395, 10, 8, 8, 64⟩,
  ⟨395, 128, 8, 8, 40⟩,
  ⟨395, 129, 6, 8, 64⟩,
  ⟨395, 130, 8, 8, 64⟩,
  ⟨395, 136, 8, 8, 64⟩,
  ⟨395, 137, 6, 8, 72⟩,
  ⟨395, 138, 8, 8, 72⟩,
  ⟨395, 256, 8, 8, 40⟩,
  ⟨395, 258, 8, 8, 64⟩,
  ⟨395, 264, 8, 8, 64⟩,
  ⟨395, 266, 8, 8, 72⟩,
  ⟨396, 4, 8, 8, 32⟩,
  ⟨396, 8, 8, 8, 32⟩,
  ⟨396, 128, 8, 8, 32⟩,
  ⟨396, 132, 8, 8, 48⟩,
  ⟨396, 136, 8, 8, 48⟩,
  ⟨396, 256, 8, 8, 32⟩,
  ⟨396, 260, 8, 8, 48⟩,
  ⟨396, 264, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range389Keys : erdos1011PriceS10A4L9Range389Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range389Domain 389 8 := by decide +kernel

theorem erdos1011PriceS10A4L9Range389Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range389Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range389 {R J : Nat}
    (hR : 389 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range389Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range389Keys erdos1011PriceS10A4L9Range389Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range389
