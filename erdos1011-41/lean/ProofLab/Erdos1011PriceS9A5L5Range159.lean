import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range159Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range159Table : List Erdos1011PriceWitness := [
  ⟨159, 1, 6, 6, 48⟩,
  ⟨159, 2, 6, 6, 48⟩,
  ⟨159, 4, 6, 6, 48⟩,
  ⟨159, 5, 6, 8, 74⟩,
  ⟨159, 8, 6, 6, 48⟩,
  ⟨159, 9, 6, 8, 74⟩,
  ⟨159, 10, 6, 8, 74⟩,
  ⟨159, 16, 6, 6, 48⟩,
  ⟨159, 18, 6, 8, 74⟩,
  ⟨159, 20, 6, 8, 74⟩,
  ⟨159, 128, 6, 6, 48⟩,
  ⟨159, 129, 6, 8, 74⟩,
  ⟨159, 130, 6, 8, 74⟩,
  ⟨159, 132, 6, 8, 74⟩,
  ⟨159, 133, 6, 10, 90⟩,
  ⟨159, 136, 6, 8, 74⟩,
  ⟨159, 137, 6, 10, 90⟩,
  ⟨159, 138, 6, 10, 90⟩,
  ⟨159, 144, 6, 8, 74⟩,
  ⟨159, 146, 6, 10, 90⟩,
  ⟨159, 148, 6, 10, 90⟩,
  ⟨160, 32, 10, 10, 20⟩,
  ⟨160, 128, 10, 10, 20⟩,
  ⟨160, 160, 0, 10, 20⟩,
  ⟨161, 1, 10, 8, 28⟩,
  ⟨161, 32, 10, 10, 30⟩,
  ⟨161, 33, 10, 10, 40⟩,
  ⟨161, 128, 10, 10, 30⟩,
  ⟨161, 129, 10, 10, 40⟩,
  ⟨161, 160, 6, 10, 36⟩,
  ⟨161, 161, 0, 10, 30⟩,
  ⟨162, 2, 10, 8, 28⟩,
  ⟨162, 32, 10, 10, 30⟩,
  ⟨162, 34, 10, 10, 40⟩,
  ⟨162, 128, 10, 10, 30⟩,
  ⟨162, 130, 10, 10, 40⟩,
  ⟨162, 160, 6, 10, 36⟩,
  ⟨162, 162, 0, 10, 30⟩,
  ⟨163, 1, 8, 8, 36⟩,
  ⟨163, 2, 8, 8, 36⟩,
  ⟨163, 32, 8, 8, 36⟩,
  ⟨163, 33, 8, 10, 54⟩,
  ⟨163, 34, 8, 10, 54⟩,
  ⟨163, 128, 8, 8, 36⟩,
  ⟨163, 129, 8, 10, 54⟩,
  ⟨163, 130, 8, 10, 54⟩,
  ⟨163, 160, 6, 10, 52⟩,
  ⟨163, 161, 6, 10, 52⟩,
  ⟨163, 162, 6, 10, 52⟩,
  ⟨164, 4, 10, 8, 28⟩,
  ⟨164, 32, 10, 10, 30⟩,
  ⟨164, 36, 10, 10, 40⟩,
  ⟨164, 128, 10, 10, 30⟩,
  ⟨164, 132, 10, 10, 40⟩,
  ⟨164, 160, 6, 10, 36⟩,
  ⟨164, 164, 0, 10, 30⟩,
  ⟨165, 1, 10, 6, 38⟩,
  ⟨165, 4, 10, 6, 38⟩,
  ⟨165, 5, 8, 8, 56⟩,
  ⟨165, 32, 8, 10, 38⟩,
  ⟨165, 33, 8, 10, 56⟩,
  ⟨165, 36, 8, 10, 56⟩,
  ⟨165, 37, 8, 10, 58⟩,
  ⟨165, 128, 8, 10, 38⟩,
  ⟨165, 129, 8, 10, 56⟩,
  ⟨165, 132, 8, 10, 56⟩,
  ⟨165, 133, 8, 10, 58⟩,
  ⟨165, 160, 6, 10, 48⟩,
  ⟨165, 161, 6, 10, 50⟩,
  ⟨165, 164, 6, 10, 50⟩,
  ⟨165, 165, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L5Range159Keys : erdos1011PriceS9A5L5Range159Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range159Domain 159 7 := by decide +kernel

theorem erdos1011PriceS9A5L5Range159Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range159Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range159 {R J : Nat}
    (hR : 159 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range159Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range159Keys erdos1011PriceS9A5L5Range159Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range159
