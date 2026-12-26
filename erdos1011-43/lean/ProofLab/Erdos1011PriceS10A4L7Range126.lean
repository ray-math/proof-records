import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range126Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range126Table : List Erdos1011PriceWitness := [
  ⟨126, 2, 8, 6, 48⟩,
  ⟨126, 4, 8, 8, 48⟩,
  ⟨126, 8, 8, 8, 48⟩,
  ⟨126, 10, 8, 8, 80⟩,
  ⟨126, 16, 8, 8, 48⟩,
  ⟨126, 18, 8, 8, 80⟩,
  ⟨126, 20, 8, 8, 80⟩,
  ⟨126, 32, 8, 8, 48⟩,
  ⟨126, 34, 8, 8, 80⟩,
  ⟨126, 36, 8, 8, 80⟩,
  ⟨126, 40, 8, 8, 80⟩,
  ⟨126, 42, 6, 8, 96⟩,
  ⟨126, 64, 8, 6, 48⟩,
  ⟨126, 66, 8, 8, 80⟩,
  ⟨126, 68, 8, 8, 80⟩,
  ⟨126, 72, 8, 8, 80⟩,
  ⟨126, 74, 8, 8, 96⟩,
  ⟨126, 80, 8, 8, 80⟩,
  ⟨126, 82, 8, 8, 96⟩,
  ⟨126, 84, 6, 8, 96⟩,
  ⟨127, 1, 6, 6, 56⟩,
  ⟨127, 2, 6, 6, 56⟩,
  ⟨127, 4, 6, 6, 56⟩,
  ⟨127, 5, 6, 8, 86⟩,
  ⟨127, 8, 6, 6, 56⟩,
  ⟨127, 9, 6, 8, 86⟩,
  ⟨127, 10, 6, 8, 86⟩,
  ⟨127, 16, 6, 6, 56⟩,
  ⟨127, 17, 6, 8, 86⟩,
  ⟨127, 18, 6, 8, 86⟩,
  ⟨127, 20, 6, 8, 86⟩,
  ⟨127, 21, 6, 8, 104⟩,
  ⟨127, 32, 6, 6, 56⟩,
  ⟨127, 33, 6, 8, 86⟩,
  ⟨127, 34, 6, 8, 86⟩,
  ⟨127, 36, 6, 8, 86⟩,
  ⟨127, 37, 6, 8, 104⟩,
  ⟨127, 40, 6, 8, 86⟩,
  ⟨127, 41, 6, 8, 104⟩,
  ⟨127, 42, 6, 8, 104⟩,
  ⟨127, 64, 6, 6, 56⟩,
  ⟨127, 66, 6, 8, 86⟩,
  ⟨127, 68, 6, 8, 86⟩,
  ⟨127, 72, 6, 8, 86⟩,
  ⟨127, 74, 6, 8, 104⟩,
  ⟨127, 80, 6, 8, 86⟩,
  ⟨127, 82, 6, 8, 104⟩,
  ⟨127, 84, 6, 8, 104⟩,
  ⟨128, 128, 0, 8, 8⟩,
  ⟨129, 1, 8, 8, 16⟩,
  ⟨129, 128, 8, 8, 16⟩,
  ⟨129, 129, 0, 8, 16⟩,
  ⟨130, 2, 8, 8, 16⟩,
  ⟨130, 128, 8, 8, 16⟩,
  ⟨130, 130, 0, 8, 16⟩,
  ⟨131, 1, 8, 8, 24⟩,
  ⟨131, 2, 8, 8, 24⟩,
  ⟨131, 128, 8, 8, 24⟩,
  ⟨131, 129, 8, 8, 32⟩,
  ⟨131, 130, 8, 8, 32⟩,
  ⟨132, 4, 8, 8, 16⟩,
  ⟨132, 128, 8, 8, 16⟩,
  ⟨132, 132, 0, 8, 16⟩,
  ⟨133, 1, 8, 8, 24⟩,
  ⟨133, 4, 8, 8, 24⟩,
  ⟨133, 5, 8, 8, 32⟩,
  ⟨133, 128, 8, 8, 24⟩,
  ⟨133, 129, 8, 8, 32⟩,
  ⟨133, 132, 8, 8, 32⟩,
  ⟨133, 133, 0, 8, 24⟩,
  ⟨134, 2, 8, 8, 24⟩,
  ⟨134, 4, 8, 8, 24⟩,
  ⟨134, 128, 8, 8, 24⟩,
  ⟨134, 130, 8, 8, 32⟩,
  ⟨134, 132, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range126Keys : erdos1011PriceS10A4L7Range126Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range126Domain 126 9 := by decide +kernel

theorem erdos1011PriceS10A4L7Range126Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range126Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range126 {R J : Nat}
    (hR : 126 ≤ R ∧ R < 135) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range126Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range126Keys erdos1011PriceS10A4L7Range126Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range126
