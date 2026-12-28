import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range241Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 8, 8, 40⟩,
  ⟨241, 16, 8, 8, 40⟩,
  ⟨241, 32, 8, 8, 40⟩,
  ⟨241, 33, 8, 8, 64⟩,
  ⟨241, 48, 8, 8, 64⟩,
  ⟨241, 64, 8, 8, 40⟩,
  ⟨241, 65, 8, 8, 64⟩,
  ⟨241, 80, 8, 8, 64⟩,
  ⟨241, 96, 8, 8, 64⟩,
  ⟨241, 97, 8, 8, 72⟩,
  ⟨241, 112, 8, 8, 72⟩,
  ⟨241, 128, 8, 8, 40⟩,
  ⟨241, 129, 8, 8, 64⟩,
  ⟨241, 144, 8, 8, 64⟩,
  ⟨241, 160, 8, 8, 64⟩,
  ⟨241, 161, 8, 8, 72⟩,
  ⟨241, 176, 8, 8, 72⟩,
  ⟨241, 192, 8, 8, 64⟩,
  ⟨241, 193, 8, 8, 72⟩,
  ⟨241, 208, 8, 8, 72⟩,
  ⟨241, 224, 6, 8, 68⟩,
  ⟨241, 225, 6, 8, 60⟩,
  ⟨241, 240, 6, 8, 60⟩,
  ⟨242, 2, 8, 6, 40⟩,
  ⟨242, 16, 8, 6, 40⟩,
  ⟨242, 18, 8, 8, 64⟩,
  ⟨242, 32, 8, 8, 40⟩,
  ⟨242, 34, 8, 8, 64⟩,
  ⟨242, 48, 8, 8, 64⟩,
  ⟨242, 50, 8, 8, 72⟩,
  ⟨242, 64, 8, 8, 40⟩,
  ⟨242, 66, 8, 8, 64⟩,
  ⟨242, 80, 8, 8, 64⟩,
  ⟨242, 82, 8, 8, 72⟩,
  ⟨242, 96, 8, 8, 64⟩,
  ⟨242, 98, 8, 8, 72⟩,
  ⟨242, 112, 8, 8, 72⟩,
  ⟨242, 114, 8, 8, 64⟩,
  ⟨242, 128, 8, 8, 40⟩,
  ⟨242, 130, 8, 8, 64⟩,
  ⟨242, 144, 8, 8, 64⟩,
  ⟨242, 146, 8, 8, 72⟩,
  ⟨242, 160, 8, 8, 64⟩,
  ⟨242, 162, 8, 8, 72⟩,
  ⟨242, 176, 8, 8, 72⟩,
  ⟨242, 178, 8, 8, 64⟩,
  ⟨242, 192, 8, 8, 64⟩,
  ⟨242, 194, 8, 8, 72⟩,
  ⟨242, 208, 8, 8, 72⟩,
  ⟨242, 210, 8, 8, 64⟩,
  ⟨242, 224, 6, 8, 64⟩,
  ⟨242, 226, 4, 8, 58⟩,
  ⟨242, 240, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range241Keys : erdos1011PriceS10A4L5Range241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range241Domain 241 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range241Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 243) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range241Keys erdos1011PriceS10A4L5Range241Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range241
