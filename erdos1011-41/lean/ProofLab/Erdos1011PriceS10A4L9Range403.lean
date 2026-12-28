import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range403Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range403Table : List Erdos1011PriceWitness := [
  ⟨403, 1, 8, 8, 40⟩,
  ⟨403, 2, 8, 8, 40⟩,
  ⟨403, 16, 8, 6, 40⟩,
  ⟨403, 17, 8, 8, 64⟩,
  ⟨403, 18, 8, 8, 64⟩,
  ⟨403, 128, 8, 8, 40⟩,
  ⟨403, 129, 8, 8, 64⟩,
  ⟨403, 130, 8, 8, 64⟩,
  ⟨403, 144, 8, 8, 64⟩,
  ⟨403, 145, 6, 8, 72⟩,
  ⟨403, 146, 8, 8, 72⟩,
  ⟨403, 256, 8, 8, 40⟩,
  ⟨403, 258, 8, 8, 64⟩,
  ⟨403, 272, 8, 8, 64⟩,
  ⟨403, 274, 6, 8, 72⟩,
  ⟨404, 4, 8, 8, 32⟩,
  ⟨404, 16, 8, 8, 32⟩,
  ⟨404, 20, 8, 8, 48⟩,
  ⟨404, 128, 8, 8, 32⟩,
  ⟨404, 132, 8, 8, 48⟩,
  ⟨404, 144, 8, 8, 48⟩,
  ⟨404, 148, 8, 8, 48⟩,
  ⟨404, 256, 8, 8, 32⟩,
  ⟨404, 260, 8, 8, 48⟩,
  ⟨404, 272, 8, 8, 48⟩,
  ⟨404, 276, 8, 8, 48⟩,
  ⟨405, 1, 8, 8, 40⟩,
  ⟨405, 4, 8, 6, 38⟩,
  ⟨405, 5, 8, 8, 64⟩,
  ⟨405, 16, 8, 6, 40⟩,
  ⟨405, 17, 8, 8, 64⟩,
  ⟨405, 20, 8, 6, 64⟩,
  ⟨405, 21, 8, 8, 72⟩,
  ⟨405, 128, 8, 8, 40⟩,
  ⟨405, 129, 8, 8, 64⟩,
  ⟨405, 132, 8, 8, 64⟩,
  ⟨405, 133, 8, 8, 72⟩,
  ⟨405, 144, 8, 8, 64⟩,
  ⟨405, 145, 8, 8, 72⟩,
  ⟨405, 148, 8, 8, 72⟩,
  ⟨405, 149, 8, 8, 64⟩,
  ⟨405, 256, 8, 8, 40⟩,
  ⟨405, 260, 8, 8, 64⟩,
  ⟨405, 272, 6, 8, 64⟩,
  ⟨405, 276, 6, 8, 72⟩,
  ⟨406, 2, 8, 8, 40⟩,
  ⟨406, 4, 8, 8, 40⟩,
  ⟨406, 16, 8, 6, 40⟩,
  ⟨406, 18, 8, 8, 64⟩,
  ⟨406, 20, 8, 8, 64⟩,
  ⟨406, 128, 8, 8, 40⟩,
  ⟨406, 130, 6, 8, 62⟩,
  ⟨406, 132, 6, 8, 62⟩,
  ⟨406, 144, 6, 8, 64⟩,
  ⟨406, 146, 6, 8, 68⟩,
  ⟨406, 148, 6, 8, 68⟩,
  ⟨406, 256, 8, 8, 40⟩,
  ⟨406, 258, 8, 8, 64⟩,
  ⟨406, 260, 8, 8, 64⟩,
  ⟨406, 272, 8, 8, 64⟩,
  ⟨406, 274, 6, 8, 72⟩,
  ⟨406, 276, 6, 8, 72⟩]

theorem erdos1011PriceS10A4L9Range403Keys : erdos1011PriceS10A4L9Range403Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range403Domain 403 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range403Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range403Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range403 {R J : Nat}
    (hR : 403 ≤ R ∧ R < 407) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range403Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range403Keys erdos1011PriceS10A4L9Range403Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range403
