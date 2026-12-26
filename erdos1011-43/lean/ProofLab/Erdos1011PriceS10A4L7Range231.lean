import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range231Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range231Table : List Erdos1011PriceWitness := [
  ⟨231, 1, 8, 8, 48⟩,
  ⟨231, 2, 8, 8, 48⟩,
  ⟨231, 4, 8, 6, 48⟩,
  ⟨231, 5, 6, 8, 78⟩,
  ⟨231, 32, 8, 6, 48⟩,
  ⟨231, 33, 6, 8, 78⟩,
  ⟨231, 34, 6, 8, 78⟩,
  ⟨231, 36, 6, 8, 80⟩,
  ⟨231, 37, 6, 8, 90⟩,
  ⟨231, 64, 8, 8, 48⟩,
  ⟨231, 66, 6, 8, 76⟩,
  ⟨231, 68, 6, 8, 78⟩,
  ⟨231, 128, 8, 8, 48⟩,
  ⟨231, 129, 6, 8, 76⟩,
  ⟨231, 130, 6, 8, 76⟩,
  ⟨231, 132, 6, 8, 78⟩,
  ⟨231, 133, 6, 8, 88⟩,
  ⟨231, 160, 6, 8, 78⟩,
  ⟨231, 161, 6, 8, 88⟩,
  ⟨231, 162, 6, 8, 88⟩,
  ⟨231, 164, 6, 8, 90⟩,
  ⟨231, 165, 6, 8, 88⟩,
  ⟨231, 192, 6, 8, 76⟩,
  ⟨231, 194, 6, 8, 86⟩,
  ⟨231, 196, 6, 8, 88⟩,
  ⟨232, 8, 8, 8, 32⟩,
  ⟨232, 32, 8, 8, 32⟩,
  ⟨232, 40, 8, 8, 48⟩,
  ⟨232, 64, 8, 8, 32⟩,
  ⟨232, 72, 8, 8, 48⟩,
  ⟨232, 128, 8, 8, 32⟩,
  ⟨232, 136, 8, 8, 48⟩,
  ⟨232, 160, 8, 8, 48⟩,
  ⟨232, 168, 8, 8, 48⟩,
  ⟨232, 192, 8, 8, 48⟩,
  ⟨232, 200, 8, 8, 48⟩,
  ⟨233, 1, 8, 8, 40⟩,
  ⟨233, 8, 8, 6, 40⟩,
  ⟨233, 9, 8, 8, 64⟩,
  ⟨233, 32, 8, 8, 40⟩,
  ⟨233, 33, 8, 8, 64⟩,
  ⟨233, 40, 8, 8, 64⟩,
  ⟨233, 41, 8, 8, 72⟩,
  ⟨233, 64, 8, 8, 40⟩,
  ⟨233, 72, 8, 8, 64⟩,
  ⟨233, 128, 8, 8, 40⟩,
  ⟨233, 129, 8, 8, 64⟩,
  ⟨233, 136, 8, 8, 64⟩,
  ⟨233, 137, 8, 8, 72⟩,
  ⟨233, 160, 8, 8, 64⟩,
  ⟨233, 161, 8, 8, 72⟩,
  ⟨233, 168, 8, 8, 72⟩,
  ⟨233, 169, 8, 8, 64⟩,
  ⟨233, 192, 8, 8, 64⟩,
  ⟨233, 200, 6, 8, 72⟩,
  ⟨234, 2, 8, 6, 40⟩,
  ⟨234, 8, 8, 6, 40⟩,
  ⟨234, 10, 8, 8, 64⟩,
  ⟨234, 32, 8, 8, 40⟩,
  ⟨234, 34, 8, 8, 64⟩,
  ⟨234, 40, 8, 8, 64⟩,
  ⟨234, 42, 8, 8, 72⟩,
  ⟨234, 64, 8, 8, 40⟩,
  ⟨234, 66, 8, 8, 64⟩,
  ⟨234, 72, 8, 8, 64⟩,
  ⟨234, 74, 8, 8, 72⟩,
  ⟨234, 128, 8, 8, 40⟩,
  ⟨234, 130, 8, 8, 64⟩,
  ⟨234, 136, 8, 8, 64⟩,
  ⟨234, 138, 8, 8, 72⟩,
  ⟨234, 160, 6, 8, 64⟩,
  ⟨234, 162, 6, 8, 70⟩,
  ⟨234, 168, 6, 8, 70⟩,
  ⟨234, 170, 6, 8, 64⟩,
  ⟨234, 192, 6, 8, 64⟩,
  ⟨234, 194, 6, 8, 70⟩,
  ⟨234, 200, 6, 8, 70⟩,
  ⟨234, 202, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range231Keys : erdos1011PriceS10A4L7Range231Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range231Domain 231 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range231Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range231Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range231 {R J : Nat}
    (hR : 231 ≤ R ∧ R < 235) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range231Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range231Keys erdos1011PriceS10A4L7Range231Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range231
