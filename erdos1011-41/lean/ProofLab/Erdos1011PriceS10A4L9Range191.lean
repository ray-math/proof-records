import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range191Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 6, 4, 50⟩,
  ⟨191, 2, 6, 6, 50⟩,
  ⟨191, 4, 6, 6, 50⟩,
  ⟨191, 5, 6, 6, 82⟩,
  ⟨191, 8, 6, 6, 50⟩,
  ⟨191, 9, 6, 6, 82⟩,
  ⟨191, 10, 4, 8, 80⟩,
  ⟨191, 16, 6, 6, 50⟩,
  ⟨191, 17, 6, 6, 82⟩,
  ⟨191, 18, 4, 8, 80⟩,
  ⟨191, 20, 4, 8, 80⟩,
  ⟨191, 21, 4, 8, 94⟩,
  ⟨191, 32, 6, 4, 50⟩,
  ⟨191, 33, 6, 6, 80⟩,
  ⟨191, 34, 6, 6, 82⟩,
  ⟨191, 36, 6, 6, 82⟩,
  ⟨191, 37, 4, 8, 102⟩,
  ⟨191, 40, 6, 6, 82⟩,
  ⟨191, 41, 4, 8, 102⟩,
  ⟨191, 42, 4, 8, 94⟩,
  ⟨191, 128, 6, 2, 48⟩,
  ⟨191, 129, 6, 4, 80⟩,
  ⟨191, 130, 6, 6, 80⟩,
  ⟨191, 132, 6, 6, 80⟩,
  ⟨191, 133, 6, 6, 102⟩,
  ⟨191, 136, 6, 6, 80⟩,
  ⟨191, 137, 6, 6, 102⟩,
  ⟨191, 138, 4, 8, 96⟩,
  ⟨191, 144, 6, 6, 80⟩,
  ⟨191, 145, 6, 6, 102⟩,
  ⟨191, 146, 4, 8, 96⟩,
  ⟨191, 148, 4, 8, 96⟩,
  ⟨191, 149, 4, 8, 102⟩,
  ⟨191, 160, 6, 4, 80⟩,
  ⟨191, 161, 6, 6, 100⟩,
  ⟨191, 162, 6, 6, 102⟩,
  ⟨191, 164, 6, 6, 102⟩,
  ⟨191, 165, 4, 8, 110⟩,
  ⟨191, 168, 6, 6, 102⟩,
  ⟨191, 169, 4, 8, 110⟩,
  ⟨191, 170, 4, 8, 102⟩,
  ⟨192, 64, 8, 8, 16⟩,
  ⟨192, 128, 8, 8, 16⟩,
  ⟨193, 1, 8, 8, 24⟩,
  ⟨193, 64, 8, 8, 24⟩,
  ⟨193, 65, 8, 8, 32⟩,
  ⟨193, 128, 8, 8, 24⟩,
  ⟨193, 129, 8, 8, 32⟩,
  ⟨194, 2, 8, 8, 24⟩,
  ⟨194, 64, 8, 8, 24⟩,
  ⟨194, 66, 8, 8, 32⟩,
  ⟨194, 128, 8, 8, 24⟩,
  ⟨194, 130, 8, 8, 32⟩,
  ⟨195, 1, 8, 8, 32⟩,
  ⟨195, 2, 8, 8, 32⟩,
  ⟨195, 64, 8, 8, 32⟩,
  ⟨195, 65, 8, 8, 48⟩,
  ⟨195, 66, 8, 8, 48⟩,
  ⟨195, 128, 8, 8, 32⟩,
  ⟨195, 129, 8, 8, 48⟩,
  ⟨195, 130, 8, 8, 48⟩,
  ⟨196, 4, 8, 8, 24⟩,
  ⟨196, 64, 8, 8, 24⟩,
  ⟨196, 68, 8, 8, 32⟩,
  ⟨196, 128, 8, 8, 24⟩,
  ⟨196, 132, 8, 8, 32⟩,
  ⟨197, 1, 8, 6, 32⟩,
  ⟨197, 4, 8, 8, 32⟩,
  ⟨197, 5, 8, 8, 48⟩,
  ⟨197, 64, 8, 8, 32⟩,
  ⟨197, 65, 8, 8, 48⟩,
  ⟨197, 68, 8, 8, 48⟩,
  ⟨197, 69, 8, 8, 48⟩,
  ⟨197, 128, 8, 8, 32⟩,
  ⟨197, 129, 8, 8, 48⟩,
  ⟨197, 132, 8, 8, 48⟩,
  ⟨197, 133, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L9Range191Keys : erdos1011PriceS10A4L9Range191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range191Domain 191 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range191Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 198) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range191Keys erdos1011PriceS10A4L9Range191Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range191
