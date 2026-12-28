import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range173Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range173Table : List Erdos1011PriceWitness := [
  ⟨173, 1, 8, 6, 40⟩,
  ⟨173, 4, 8, 8, 40⟩,
  ⟨173, 5, 6, 8, 64⟩,
  ⟨173, 8, 8, 8, 40⟩,
  ⟨173, 9, 6, 8, 64⟩,
  ⟨173, 32, 8, 6, 40⟩,
  ⟨173, 33, 8, 6, 64⟩,
  ⟨173, 36, 6, 8, 64⟩,
  ⟨173, 37, 6, 8, 70⟩,
  ⟨173, 40, 6, 8, 64⟩,
  ⟨173, 41, 6, 8, 70⟩,
  ⟨173, 128, 8, 6, 40⟩,
  ⟨173, 129, 8, 8, 64⟩,
  ⟨173, 132, 6, 8, 64⟩,
  ⟨173, 133, 6, 8, 70⟩,
  ⟨173, 136, 6, 8, 64⟩,
  ⟨173, 137, 6, 8, 70⟩,
  ⟨173, 160, 8, 8, 64⟩,
  ⟨173, 161, 8, 8, 72⟩,
  ⟨173, 164, 6, 8, 70⟩,
  ⟨173, 165, 6, 8, 64⟩,
  ⟨173, 168, 6, 8, 70⟩,
  ⟨173, 169, 6, 8, 64⟩,
  ⟨174, 2, 8, 8, 40⟩,
  ⟨174, 4, 8, 8, 40⟩,
  ⟨174, 8, 8, 8, 40⟩,
  ⟨174, 10, 8, 8, 64⟩,
  ⟨174, 32, 8, 6, 38⟩,
  ⟨174, 34, 8, 8, 64⟩,
  ⟨174, 36, 8, 8, 64⟩,
  ⟨174, 40, 8, 8, 64⟩,
  ⟨174, 42, 8, 8, 72⟩,
  ⟨174, 128, 8, 6, 40⟩,
  ⟨174, 130, 8, 8, 64⟩,
  ⟨174, 132, 6, 8, 64⟩,
  ⟨174, 136, 8, 8, 64⟩,
  ⟨174, 138, 8, 8, 72⟩,
  ⟨174, 160, 8, 6, 64⟩,
  ⟨174, 162, 8, 8, 72⟩,
  ⟨174, 164, 6, 8, 72⟩,
  ⟨174, 168, 8, 8, 72⟩,
  ⟨174, 170, 8, 8, 64⟩,
  ⟨175, 1, 8, 6, 48⟩,
  ⟨175, 2, 8, 8, 48⟩,
  ⟨175, 4, 8, 8, 48⟩,
  ⟨175, 5, 6, 8, 74⟩,
  ⟨175, 8, 8, 6, 48⟩,
  ⟨175, 9, 6, 8, 80⟩,
  ⟨175, 10, 6, 8, 74⟩,
  ⟨175, 32, 8, 4, 46⟩,
  ⟨175, 33, 8, 6, 78⟩,
  ⟨175, 34, 6, 8, 76⟩,
  ⟨175, 36, 6, 8, 76⟩,
  ⟨175, 37, 6, 8, 88⟩,
  ⟨175, 40, 8, 6, 80⟩,
  ⟨175, 41, 6, 8, 94⟩,
  ⟨175, 42, 6, 8, 88⟩,
  ⟨175, 128, 8, 4, 46⟩,
  ⟨175, 129, 8, 6, 80⟩,
  ⟨175, 130, 6, 8, 76⟩,
  ⟨175, 132, 6, 8, 76⟩,
  ⟨175, 133, 6, 8, 88⟩,
  ⟨175, 136, 8, 6, 78⟩,
  ⟨175, 137, 6, 8, 94⟩,
  ⟨175, 138, 6, 8, 88⟩,
  ⟨175, 160, 8, 6, 76⟩,
  ⟨175, 161, 6, 6, 96⟩,
  ⟨175, 162, 6, 8, 90⟩,
  ⟨175, 164, 6, 8, 90⟩,
  ⟨175, 165, 6, 8, 90⟩,
  ⟨175, 168, 6, 6, 96⟩,
  ⟨175, 169, 6, 8, 96⟩,
  ⟨175, 170, 6, 8, 90⟩,
  ⟨176, 16, 8, 8, 24⟩,
  ⟨176, 32, 8, 8, 24⟩,
  ⟨176, 128, 8, 8, 24⟩,
  ⟨176, 144, 8, 8, 32⟩,
  ⟨176, 160, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range173Keys : erdos1011PriceS10A4L9Range173Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range173Domain 173 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range173Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range173Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range173 {R J : Nat}
    (hR : 173 ≤ R ∧ R < 177) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range173Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range173Keys erdos1011PriceS10A4L9Range173Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range173
