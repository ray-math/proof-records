import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range241Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range241Table : List Erdos1011PriceWitness := [
  ⟨241, 1, 6, 6, 36⟩,
  ⟨241, 16, 6, 6, 36⟩,
  ⟨241, 32, 6, 6, 36⟩,
  ⟨241, 33, 6, 8, 56⟩,
  ⟨241, 48, 6, 8, 56⟩,
  ⟨241, 64, 6, 6, 36⟩,
  ⟨241, 65, 6, 8, 56⟩,
  ⟨241, 80, 6, 8, 56⟩,
  ⟨241, 96, 6, 8, 56⟩,
  ⟨241, 97, 6, 8, 68⟩,
  ⟨241, 112, 6, 8, 68⟩,
  ⟨241, 128, 6, 6, 36⟩,
  ⟨241, 129, 6, 8, 56⟩,
  ⟨241, 144, 6, 8, 56⟩,
  ⟨241, 160, 6, 8, 56⟩,
  ⟨241, 161, 6, 8, 68⟩,
  ⟨241, 176, 6, 8, 68⟩,
  ⟨241, 192, 6, 8, 56⟩,
  ⟨241, 193, 6, 8, 68⟩,
  ⟨241, 208, 6, 8, 68⟩,
  ⟨241, 224, 4, 10, 62⟩,
  ⟨241, 225, 4, 10, 60⟩,
  ⟨241, 240, 4, 10, 60⟩,
  ⟨242, 2, 8, 4, 38⟩,
  ⟨242, 16, 8, 4, 38⟩,
  ⟨242, 18, 6, 6, 60⟩,
  ⟨242, 32, 6, 8, 40⟩,
  ⟨242, 34, 6, 8, 60⟩,
  ⟨242, 48, 6, 8, 60⟩,
  ⟨242, 50, 6, 8, 68⟩,
  ⟨242, 64, 6, 8, 40⟩,
  ⟨242, 66, 6, 8, 60⟩,
  ⟨242, 80, 6, 8, 60⟩,
  ⟨242, 82, 6, 8, 68⟩,
  ⟨242, 96, 6, 8, 60⟩,
  ⟨242, 98, 6, 8, 70⟩,
  ⟨242, 112, 6, 8, 70⟩,
  ⟨242, 114, 6, 10, 68⟩,
  ⟨242, 128, 6, 8, 40⟩,
  ⟨242, 130, 6, 8, 60⟩,
  ⟨242, 144, 6, 8, 60⟩,
  ⟨242, 146, 6, 8, 68⟩,
  ⟨242, 160, 6, 8, 60⟩,
  ⟨242, 162, 6, 8, 70⟩,
  ⟨242, 176, 6, 8, 70⟩,
  ⟨242, 178, 6, 10, 68⟩,
  ⟨242, 192, 6, 8, 60⟩,
  ⟨242, 194, 6, 8, 70⟩,
  ⟨242, 208, 6, 8, 70⟩,
  ⟨242, 210, 6, 10, 68⟩,
  ⟨242, 224, 3, 10, 58⟩,
  ⟨242, 226, 0, 10, 56⟩,
  ⟨242, 240, 0, 10, 56⟩,
  ⟨242, 242, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L5Range241Keys : erdos1011PriceS9A5L5Range241Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range241Domain 241 2 := by decide +kernel

theorem erdos1011PriceS9A5L5Range241Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range241Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range241 {R J : Nat}
    (hR : 241 ≤ R ∧ R < 243) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range241Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range241Keys erdos1011PriceS9A5L5Range241Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range241
