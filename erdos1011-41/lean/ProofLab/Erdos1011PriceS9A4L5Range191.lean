import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range191Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 4, 4, 42⟩,
  ⟨191, 2, 4, 4, 42⟩,
  ⟨191, 4, 4, 4, 42⟩,
  ⟨191, 5, 4, 6, 64⟩,
  ⟨191, 8, 4, 4, 42⟩,
  ⟨191, 9, 4, 6, 64⟩,
  ⟨191, 10, 4, 6, 64⟩,
  ⟨191, 16, 4, 4, 42⟩,
  ⟨191, 18, 4, 6, 64⟩,
  ⟨191, 20, 4, 6, 64⟩,
  ⟨191, 32, 4, 4, 42⟩,
  ⟨191, 33, 4, 6, 64⟩,
  ⟨191, 34, 4, 6, 64⟩,
  ⟨191, 36, 4, 6, 64⟩,
  ⟨191, 37, 4, 8, 80⟩,
  ⟨191, 40, 4, 6, 64⟩,
  ⟨191, 41, 4, 8, 80⟩,
  ⟨191, 42, 4, 8, 80⟩,
  ⟨191, 48, 4, 6, 64⟩,
  ⟨191, 50, 4, 8, 80⟩,
  ⟨191, 52, 4, 8, 80⟩,
  ⟨191, 128, 4, 4, 42⟩,
  ⟨191, 129, 4, 6, 64⟩,
  ⟨191, 130, 4, 6, 64⟩,
  ⟨191, 132, 4, 6, 64⟩,
  ⟨191, 133, 4, 8, 80⟩,
  ⟨191, 136, 4, 6, 64⟩,
  ⟨191, 137, 4, 8, 80⟩,
  ⟨191, 138, 4, 8, 80⟩,
  ⟨191, 144, 4, 6, 64⟩,
  ⟨191, 146, 4, 8, 80⟩,
  ⟨191, 148, 4, 8, 80⟩,
  ⟨191, 160, 4, 6, 64⟩,
  ⟨191, 161, 4, 8, 80⟩,
  ⟨191, 162, 4, 8, 80⟩,
  ⟨191, 164, 4, 8, 80⟩,
  ⟨191, 165, 4, 8, 86⟩,
  ⟨191, 168, 4, 8, 80⟩,
  ⟨191, 169, 4, 8, 86⟩,
  ⟨191, 170, 4, 8, 86⟩,
  ⟨191, 176, 4, 8, 80⟩,
  ⟨191, 178, 4, 8, 86⟩,
  ⟨191, 180, 4, 8, 86⟩,
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨192, 192, 0, 8, 16⟩,
  ⟨193, 1, 8, 8, 24⟩,
  ⟨193, 64, 8, 8, 24⟩,
  ⟨193, 65, 8, 8, 32⟩,
  ⟨193, 128, 8, 8, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨193, 192, 6, 8, 32⟩,
  ⟨193, 193, 0, 8, 24⟩,
  ⟨194, 2, 8, 8, 24⟩,
  ⟨194, 64, 8, 8, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 8, 8, 24⟩,
  ⟨194, 130, 8, 8, 32⟩,
  ⟨194, 192, 6, 8, 32⟩,
  ⟨194, 194, 0, 8, 24⟩,
  ⟨195, 1, 8, 8, 32⟩,
  ⟨195, 2, 8, 8, 32⟩,
  ⟨195, 64, 8, 8, 32⟩,
  ⟨195, 65, 8, 8, 48⟩,
  ⟨195, 66, 8, 8, 48⟩,
  ⟨195, 128, 8, 8, 32⟩,
  ⟨195, 129, 8, 8, 48⟩,
  ⟨195, 130, 8, 8, 48⟩,
  ⟨195, 192, 6, 8, 48⟩,
  ⟨195, 193, 6, 8, 46⟩,
  ⟨195, 194, 6, 8, 46⟩,
  ⟨196, 4, 8, 8, 24⟩,
  ⟨196, 64, 8, 8, 24⟩,
  ⟨196, 68, 8, 8, 32⟩,
  ⟨196, 128, 8, 8, 24⟩,
  ⟨196, 132, 8, 8, 32⟩,
  ⟨196, 192, 6, 8, 32⟩,
  ⟨196, 196, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L5Range191Keys : erdos1011PriceS9A4L5Range191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range191Domain 191 6 := by decide +kernel

theorem erdos1011PriceS9A4L5Range191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range191Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range191Keys erdos1011PriceS9A4L5Range191Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range191
