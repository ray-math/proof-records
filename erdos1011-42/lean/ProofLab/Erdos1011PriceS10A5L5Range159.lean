import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range159Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range159Table : List Erdos1011PriceWitness := [
  ⟨159, 1, 8, 8, 60⟩,
  ⟨159, 2, 8, 8, 60⟩,
  ⟨159, 4, 8, 8, 60⟩,
  ⟨159, 5, 8, 10, 92⟩,
  ⟨159, 8, 8, 8, 60⟩,
  ⟨159, 9, 8, 10, 92⟩,
  ⟨159, 10, 8, 10, 92⟩,
  ⟨159, 16, 8, 8, 60⟩,
  ⟨159, 18, 8, 10, 92⟩,
  ⟨159, 20, 8, 10, 92⟩,
  ⟨159, 128, 8, 8, 60⟩,
  ⟨159, 129, 8, 10, 92⟩,
  ⟨159, 130, 8, 10, 92⟩,
  ⟨159, 132, 8, 10, 92⟩,
  ⟨159, 133, 8, 10, 108⟩,
  ⟨159, 136, 8, 10, 92⟩,
  ⟨159, 137, 8, 10, 108⟩,
  ⟨159, 138, 8, 10, 108⟩,
  ⟨159, 144, 8, 10, 92⟩,
  ⟨159, 146, 8, 10, 108⟩,
  ⟨159, 148, 8, 10, 108⟩,
  ⟨160, 32, 10, 10, 20⟩,
  ⟨160, 128, 10, 10, 20⟩,
  ⟨160, 160, 0, 10, 20⟩,
  ⟨161, 1, 10, 10, 30⟩,
  ⟨161, 32, 10, 10, 30⟩,
  ⟨161, 33, 10, 10, 40⟩,
  ⟨161, 128, 10, 10, 30⟩,
  ⟨161, 129, 10, 10, 40⟩,
  ⟨161, 160, 8, 10, 40⟩,
  ⟨161, 161, 0, 10, 30⟩,
  ⟨162, 2, 10, 10, 30⟩,
  ⟨162, 32, 10, 10, 30⟩,
  ⟨162, 34, 10, 10, 40⟩,
  ⟨162, 128, 10, 10, 30⟩,
  ⟨162, 130, 10, 10, 40⟩,
  ⟨162, 160, 8, 10, 40⟩,
  ⟨162, 162, 0, 10, 30⟩,
  ⟨163, 1, 10, 10, 40⟩,
  ⟨163, 2, 10, 10, 40⟩,
  ⟨163, 32, 10, 10, 40⟩,
  ⟨163, 33, 10, 10, 60⟩,
  ⟨163, 34, 10, 10, 60⟩,
  ⟨163, 128, 10, 10, 40⟩,
  ⟨163, 129, 10, 10, 60⟩,
  ⟨163, 130, 10, 10, 60⟩,
  ⟨163, 160, 8, 10, 60⟩,
  ⟨163, 161, 8, 10, 58⟩,
  ⟨163, 162, 8, 10, 58⟩,
  ⟨164, 4, 10, 10, 30⟩,
  ⟨164, 32, 10, 10, 30⟩,
  ⟨164, 36, 10, 10, 40⟩,
  ⟨164, 128, 10, 10, 30⟩,
  ⟨164, 132, 10, 10, 40⟩,
  ⟨164, 160, 8, 10, 40⟩,
  ⟨164, 164, 0, 10, 30⟩,
  ⟨165, 1, 10, 8, 40⟩,
  ⟨165, 4, 10, 8, 40⟩,
  ⟨165, 5, 10, 10, 60⟩,
  ⟨165, 32, 10, 10, 40⟩,
  ⟨165, 33, 10, 10, 60⟩,
  ⟨165, 36, 10, 10, 60⟩,
  ⟨165, 37, 10, 10, 60⟩,
  ⟨165, 128, 10, 10, 40⟩,
  ⟨165, 129, 10, 10, 60⟩,
  ⟨165, 132, 10, 10, 60⟩,
  ⟨165, 133, 10, 10, 60⟩,
  ⟨165, 160, 8, 10, 56⟩,
  ⟨165, 161, 8, 10, 56⟩,
  ⟨165, 164, 8, 10, 56⟩,
  ⟨165, 165, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range159Keys : erdos1011PriceS10A5L5Range159Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range159Domain 159 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range159Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range159Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range159 {R J : Nat}
    (hR : 159 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range159Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range159Keys erdos1011PriceS10A5L5Range159Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range159
