import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range186Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 8, 6, 40⟩,
  ⟨186, 8, 8, 8, 40⟩,
  ⟨186, 10, 8, 8, 64⟩,
  ⟨186, 16, 8, 8, 40⟩,
  ⟨186, 18, 8, 8, 64⟩,
  ⟨186, 32, 8, 8, 40⟩,
  ⟨186, 34, 8, 8, 64⟩,
  ⟨186, 40, 8, 8, 64⟩,
  ⟨186, 42, 8, 8, 72⟩,
  ⟨186, 48, 8, 8, 64⟩,
  ⟨186, 50, 8, 8, 72⟩,
  ⟨186, 128, 8, 8, 40⟩,
  ⟨186, 130, 8, 8, 64⟩,
  ⟨186, 136, 8, 8, 64⟩,
  ⟨186, 138, 8, 8, 72⟩,
  ⟨186, 144, 8, 8, 64⟩,
  ⟨186, 146, 8, 8, 72⟩,
  ⟨186, 160, 8, 8, 64⟩,
  ⟨186, 162, 8, 8, 72⟩,
  ⟨186, 168, 6, 8, 70⟩,
  ⟨186, 170, 6, 8, 64⟩,
  ⟨186, 176, 6, 8, 70⟩,
  ⟨186, 178, 6, 8, 64⟩,
  ⟨187, 1, 8, 8, 48⟩,
  ⟨187, 2, 8, 6, 48⟩,
  ⟨187, 8, 8, 6, 48⟩,
  ⟨187, 9, 8, 8, 80⟩,
  ⟨187, 10, 8, 8, 80⟩,
  ⟨187, 16, 8, 8, 48⟩,
  ⟨187, 18, 8, 8, 80⟩,
  ⟨187, 32, 8, 8, 48⟩,
  ⟨187, 33, 8, 8, 80⟩,
  ⟨187, 34, 8, 8, 80⟩,
  ⟨187, 40, 8, 8, 80⟩,
  ⟨187, 41, 6, 8, 96⟩,
  ⟨187, 42, 8, 8, 96⟩,
  ⟨187, 48, 8, 8, 80⟩,
  ⟨187, 50, 6, 8, 96⟩,
  ⟨187, 128, 8, 8, 48⟩,
  ⟨187, 129, 8, 8, 80⟩,
  ⟨187, 130, 8, 8, 80⟩,
  ⟨187, 136, 8, 8, 80⟩,
  ⟨187, 137, 6, 8, 96⟩,
  ⟨187, 138, 8, 8, 96⟩,
  ⟨187, 144, 8, 8, 80⟩,
  ⟨187, 146, 6, 8, 96⟩,
  ⟨187, 160, 8, 8, 80⟩,
  ⟨187, 161, 6, 8, 90⟩,
  ⟨187, 162, 6, 8, 96⟩,
  ⟨187, 168, 6, 8, 96⟩,
  ⟨187, 169, 6, 8, 90⟩,
  ⟨187, 170, 6, 8, 96⟩,
  ⟨187, 176, 6, 8, 90⟩,
  ⟨187, 178, 6, 8, 90⟩,
  ⟨188, 4, 8, 8, 40⟩,
  ⟨188, 8, 8, 8, 40⟩,
  ⟨188, 16, 8, 8, 40⟩,
  ⟨188, 20, 8, 8, 64⟩,
  ⟨188, 32, 8, 8, 40⟩,
  ⟨188, 36, 8, 8, 64⟩,
  ⟨188, 40, 8, 8, 64⟩,
  ⟨188, 48, 8, 8, 64⟩,
  ⟨188, 52, 8, 8, 72⟩,
  ⟨188, 128, 8, 8, 40⟩,
  ⟨188, 132, 8, 8, 64⟩,
  ⟨188, 136, 8, 8, 64⟩,
  ⟨188, 144, 8, 8, 64⟩,
  ⟨188, 148, 8, 8, 72⟩,
  ⟨188, 160, 8, 8, 64⟩,
  ⟨188, 164, 8, 8, 72⟩,
  ⟨188, 168, 8, 8, 72⟩,
  ⟨188, 176, 8, 8, 72⟩,
  ⟨188, 180, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range186Keys : erdos1011PriceS10A4L5Range186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range186Domain 186 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range186Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range186Keys erdos1011PriceS10A4L5Range186Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range186
