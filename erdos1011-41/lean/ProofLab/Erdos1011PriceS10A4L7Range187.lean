import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range187Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range187Table : List Erdos1011PriceWitness := [
  ⟨187, 1, 8, 6, 48⟩,
  ⟨187, 2, 8, 6, 48⟩,
  ⟨187, 8, 8, 6, 48⟩,
  ⟨187, 9, 8, 8, 80⟩,
  ⟨187, 10, 8, 8, 80⟩,
  ⟨187, 16, 8, 8, 48⟩,
  ⟨187, 17, 6, 8, 78⟩,
  ⟨187, 18, 6, 8, 78⟩,
  ⟨187, 32, 8, 6, 48⟩,
  ⟨187, 33, 8, 8, 80⟩,
  ⟨187, 34, 8, 8, 80⟩,
  ⟨187, 40, 8, 8, 80⟩,
  ⟨187, 41, 6, 8, 96⟩,
  ⟨187, 42, 6, 8, 96⟩,
  ⟨187, 128, 8, 8, 48⟩,
  ⟨187, 129, 6, 8, 78⟩,
  ⟨187, 130, 6, 8, 78⟩,
  ⟨187, 136, 6, 8, 78⟩,
  ⟨187, 137, 6, 8, 90⟩,
  ⟨187, 138, 6, 8, 90⟩,
  ⟨187, 144, 6, 8, 72⟩,
  ⟨187, 145, 6, 8, 84⟩,
  ⟨187, 146, 6, 8, 84⟩,
  ⟨187, 160, 6, 8, 78⟩,
  ⟨187, 161, 6, 8, 90⟩,
  ⟨187, 162, 6, 8, 90⟩,
  ⟨187, 168, 6, 8, 90⟩,
  ⟨187, 169, 6, 8, 90⟩,
  ⟨187, 170, 6, 8, 90⟩,
  ⟨188, 4, 8, 8, 40⟩,
  ⟨188, 8, 8, 8, 40⟩,
  ⟨188, 16, 8, 8, 40⟩,
  ⟨188, 20, 8, 8, 64⟩,
  ⟨188, 32, 8, 8, 40⟩,
  ⟨188, 36, 8, 8, 64⟩,
  ⟨188, 40, 8, 8, 64⟩,
  ⟨188, 128, 8, 8, 40⟩,
  ⟨188, 132, 8, 8, 64⟩,
  ⟨188, 136, 8, 8, 64⟩,
  ⟨188, 144, 8, 8, 64⟩,
  ⟨188, 148, 8, 8, 72⟩,
  ⟨188, 160, 8, 8, 64⟩,
  ⟨188, 164, 8, 8, 72⟩,
  ⟨188, 168, 8, 8, 72⟩,
  ⟨189, 1, 8, 4, 46⟩,
  ⟨189, 4, 8, 6, 48⟩,
  ⟨189, 5, 8, 6, 80⟩,
  ⟨189, 8, 8, 8, 48⟩,
  ⟨189, 9, 8, 8, 80⟩,
  ⟨189, 16, 8, 8, 48⟩,
  ⟨189, 17, 8, 8, 80⟩,
  ⟨189, 20, 8, 8, 80⟩,
  ⟨189, 21, 6, 8, 96⟩,
  ⟨189, 32, 8, 6, 48⟩,
  ⟨189, 33, 8, 6, 80⟩,
  ⟨189, 36, 8, 8, 80⟩,
  ⟨189, 37, 8, 8, 96⟩,
  ⟨189, 40, 8, 8, 80⟩,
  ⟨189, 41, 6, 8, 96⟩,
  ⟨189, 128, 8, 8, 48⟩,
  ⟨189, 129, 8, 8, 80⟩,
  ⟨189, 132, 8, 8, 80⟩,
  ⟨189, 133, 6, 8, 96⟩,
  ⟨189, 136, 6, 8, 76⟩,
  ⟨189, 137, 6, 8, 90⟩,
  ⟨189, 144, 6, 8, 76⟩,
  ⟨189, 145, 6, 8, 90⟩,
  ⟨189, 148, 6, 8, 88⟩,
  ⟨189, 149, 6, 8, 90⟩,
  ⟨189, 160, 8, 8, 80⟩,
  ⟨189, 161, 6, 8, 96⟩,
  ⟨189, 164, 6, 8, 94⟩,
  ⟨189, 165, 6, 8, 96⟩,
  ⟨189, 168, 6, 8, 88⟩,
  ⟨189, 169, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L7Range187Keys : erdos1011PriceS10A4L7Range187Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range187Domain 187 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range187Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range187Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range187 {R J : Nat}
    (hR : 187 ≤ R ∧ R < 190) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range187Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range187Keys erdos1011PriceS10A4L7Range187Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range187
