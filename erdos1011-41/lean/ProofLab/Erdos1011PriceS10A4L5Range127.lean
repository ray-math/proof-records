import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range127Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range127Table : List Erdos1011PriceWitness := [
  ⟨127, 1, 6, 6, 56⟩,
  ⟨127, 2, 6, 6, 56⟩,
  ⟨127, 4, 6, 6, 56⟩,
  ⟨127, 5, 6, 8, 86⟩,
  ⟨127, 8, 6, 6, 56⟩,
  ⟨127, 9, 6, 8, 86⟩,
  ⟨127, 10, 6, 8, 86⟩,
  ⟨127, 16, 6, 6, 56⟩,
  ⟨127, 18, 6, 8, 86⟩,
  ⟨127, 20, 6, 8, 86⟩,
  ⟨127, 32, 6, 6, 56⟩,
  ⟨127, 33, 6, 8, 86⟩,
  ⟨127, 34, 6, 8, 86⟩,
  ⟨127, 36, 6, 8, 86⟩,
  ⟨127, 37, 6, 8, 104⟩,
  ⟨127, 40, 6, 8, 86⟩,
  ⟨127, 41, 6, 8, 104⟩,
  ⟨127, 42, 6, 8, 104⟩,
  ⟨127, 48, 6, 8, 86⟩,
  ⟨127, 50, 6, 8, 104⟩,
  ⟨127, 52, 6, 8, 104⟩,
  ⟨127, 64, 6, 6, 56⟩,
  ⟨127, 65, 6, 8, 86⟩,
  ⟨127, 66, 6, 8, 86⟩,
  ⟨127, 68, 6, 8, 86⟩,
  ⟨127, 69, 6, 8, 104⟩,
  ⟨127, 72, 6, 8, 86⟩,
  ⟨127, 73, 6, 8, 104⟩,
  ⟨127, 74, 6, 8, 104⟩,
  ⟨127, 80, 6, 8, 86⟩,
  ⟨127, 82, 6, 8, 104⟩,
  ⟨127, 84, 6, 8, 104⟩,
  ⟨127, 96, 6, 8, 86⟩,
  ⟨127, 97, 6, 8, 104⟩,
  ⟨127, 98, 6, 8, 104⟩,
  ⟨127, 100, 6, 8, 104⟩,
  ⟨127, 101, 4, 8, 110⟩,
  ⟨127, 104, 6, 8, 104⟩,
  ⟨127, 105, 4, 8, 110⟩,
  ⟨127, 106, 4, 8, 110⟩,
  ⟨127, 112, 6, 8, 104⟩,
  ⟨127, 114, 4, 8, 110⟩,
  ⟨127, 116, 4, 8, 110⟩,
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
  ⟨134, 132, 8, 8, 32⟩,
  ⟨135, 1, 8, 8, 32⟩,
  ⟨135, 2, 8, 8, 32⟩,
  ⟨135, 4, 8, 8, 32⟩,
  ⟨135, 5, 8, 8, 48⟩,
  ⟨135, 128, 8, 8, 32⟩,
  ⟨135, 129, 8, 8, 48⟩,
  ⟨135, 130, 8, 8, 48⟩,
  ⟨135, 132, 8, 8, 48⟩,
  ⟨135, 133, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range127Keys : erdos1011PriceS10A4L5Range127Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range127Domain 127 9 := by decide +kernel

theorem erdos1011PriceS10A4L5Range127Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range127Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range127 {R J : Nat}
    (hR : 127 ≤ R ∧ R < 136) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range127Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range127Keys erdos1011PriceS10A4L5Range127Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range127
