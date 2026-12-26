import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range191Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 6, 6, 56⟩,
  ⟨191, 2, 6, 6, 56⟩,
  ⟨191, 4, 6, 6, 56⟩,
  ⟨191, 5, 6, 8, 86⟩,
  ⟨191, 8, 6, 6, 56⟩,
  ⟨191, 9, 6, 8, 86⟩,
  ⟨191, 10, 6, 8, 86⟩,
  ⟨191, 16, 6, 6, 56⟩,
  ⟨191, 18, 6, 8, 86⟩,
  ⟨191, 20, 6, 8, 86⟩,
  ⟨191, 32, 6, 6, 56⟩,
  ⟨191, 33, 6, 8, 86⟩,
  ⟨191, 34, 6, 8, 86⟩,
  ⟨191, 36, 6, 8, 86⟩,
  ⟨191, 37, 6, 8, 104⟩,
  ⟨191, 40, 6, 8, 86⟩,
  ⟨191, 41, 6, 8, 104⟩,
  ⟨191, 42, 6, 8, 104⟩,
  ⟨191, 48, 6, 8, 86⟩,
  ⟨191, 50, 6, 8, 104⟩,
  ⟨191, 52, 6, 8, 104⟩,
  ⟨191, 128, 6, 6, 56⟩,
  ⟨191, 129, 6, 8, 86⟩,
  ⟨191, 130, 6, 8, 86⟩,
  ⟨191, 132, 6, 8, 86⟩,
  ⟨191, 133, 6, 8, 104⟩,
  ⟨191, 136, 6, 8, 86⟩,
  ⟨191, 137, 6, 8, 104⟩,
  ⟨191, 138, 6, 8, 104⟩,
  ⟨191, 144, 6, 8, 86⟩,
  ⟨191, 146, 6, 8, 104⟩,
  ⟨191, 148, 6, 8, 104⟩,
  ⟨191, 160, 6, 8, 86⟩,
  ⟨191, 161, 6, 8, 104⟩,
  ⟨191, 162, 6, 8, 104⟩,
  ⟨191, 164, 6, 8, 104⟩,
  ⟨191, 165, 4, 8, 110⟩,
  ⟨191, 168, 6, 8, 104⟩,
  ⟨191, 169, 4, 8, 110⟩,
  ⟨191, 170, 4, 8, 110⟩,
  ⟨191, 176, 6, 8, 104⟩,
  ⟨191, 178, 4, 8, 110⟩,
  ⟨191, 180, 4, 8, 110⟩,
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨192, 192, 0, 8, 16⟩,
  ⟨193, 1, 8, 8, 24⟩,
  ⟨193, 64, 8, 8, 24⟩,
  ⟨193, 65, 8, 8, 32⟩,
  ⟨193, 128, 8, 8, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨193, 192, 8, 8, 32⟩,
  ⟨193, 193, 0, 8, 24⟩,
  ⟨194, 2, 8, 8, 24⟩,
  ⟨194, 64, 8, 8, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 8, 8, 24⟩,
  ⟨194, 130, 8, 8, 32⟩,
  ⟨194, 192, 8, 8, 32⟩,
  ⟨194, 194, 0, 8, 24⟩,
  ⟨195, 1, 8, 8, 32⟩,
  ⟨195, 2, 8, 8, 32⟩,
  ⟨195, 64, 8, 8, 32⟩,
  ⟨195, 65, 8, 8, 48⟩,
  ⟨195, 66, 8, 8, 48⟩,
  ⟨195, 128, 8, 8, 32⟩,
  ⟨195, 129, 8, 8, 48⟩,
  ⟨195, 130, 8, 8, 48⟩,
  ⟨195, 192, 8, 8, 48⟩,
  ⟨195, 193, 8, 8, 48⟩,
  ⟨195, 194, 8, 8, 48⟩,
  ⟨196, 4, 8, 8, 24⟩,
  ⟨196, 64, 8, 8, 24⟩,
  ⟨196, 68, 8, 8, 32⟩,
  ⟨196, 128, 8, 8, 24⟩,
  ⟨196, 132, 8, 8, 32⟩,
  ⟨196, 192, 8, 8, 32⟩,
  ⟨196, 196, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range191Keys : erdos1011PriceS10A4L5Range191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range191Domain 191 6 := by decide +kernel

theorem erdos1011PriceS10A4L5Range191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range191Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range191Keys erdos1011PriceS10A4L5Range191Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range191
