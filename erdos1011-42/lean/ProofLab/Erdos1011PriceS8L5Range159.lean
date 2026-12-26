import ProofLab.Erdos1011PriceS8L5Base

def erdos1011PriceS8L5Range159Domain : List Nat := (erdos1011CapUniverse 8 5 5).filter (fun J => decide (0 ≤ J ∧ J < 256))
def erdos1011PriceS8L5Range159Table : List Erdos1011PriceWitness := [
  ⟨159, 1, 4, 4, 36⟩,
  ⟨159, 2, 4, 4, 36⟩,
  ⟨159, 4, 4, 4, 36⟩,
  ⟨159, 5, 4, 6, 54⟩,
  ⟨159, 8, 4, 4, 36⟩,
  ⟨159, 9, 4, 6, 54⟩,
  ⟨159, 10, 4, 6, 54⟩,
  ⟨159, 16, 4, 4, 36⟩,
  ⟨159, 18, 4, 6, 54⟩,
  ⟨159, 20, 4, 6, 54⟩,
  ⟨159, 128, 4, 4, 36⟩,
  ⟨159, 129, 4, 6, 54⟩,
  ⟨159, 130, 4, 6, 54⟩,
  ⟨159, 132, 4, 6, 54⟩,
  ⟨159, 133, 4, 8, 68⟩,
  ⟨159, 136, 4, 6, 54⟩,
  ⟨159, 137, 4, 8, 68⟩,
  ⟨159, 138, 4, 8, 68⟩,
  ⟨159, 144, 4, 6, 54⟩,
  ⟨159, 146, 4, 8, 68⟩,
  ⟨159, 148, 4, 8, 68⟩,
  ⟨160, 32, 8, 8, 16⟩,
  ⟨160, 128, 8, 8, 16⟩,
  ⟨160, 160, 0, 10, 20⟩,
  ⟨161, 1, 8, 6, 22⟩,
  ⟨161, 32, 8, 8, 24⟩,
  ⟨161, 33, 8, 8, 32⟩,
  ⟨161, 128, 8, 8, 24⟩,
  ⟨161, 129, 8, 8, 32⟩,
  ⟨161, 160, 4, 10, 32⟩,
  ⟨161, 161, 0, 10, 30⟩,
  ⟨162, 2, 8, 6, 22⟩,
  ⟨162, 32, 8, 8, 24⟩,
  ⟨162, 34, 8, 8, 32⟩,
  ⟨162, 128, 8, 8, 24⟩,
  ⟨162, 130, 8, 8, 32⟩,
  ⟨162, 160, 4, 10, 32⟩,
  ⟨162, 162, 0, 10, 30⟩,
  ⟨163, 1, 6, 6, 28⟩,
  ⟨163, 2, 6, 6, 28⟩,
  ⟨163, 32, 6, 6, 28⟩,
  ⟨163, 33, 6, 8, 42⟩,
  ⟨163, 34, 6, 8, 42⟩,
  ⟨163, 128, 6, 6, 28⟩,
  ⟨163, 129, 6, 8, 42⟩,
  ⟨163, 130, 6, 8, 42⟩,
  ⟨163, 160, 4, 8, 42⟩,
  ⟨163, 161, 4, 8, 46⟩,
  ⟨163, 162, 4, 8, 46⟩,
  ⟨164, 4, 8, 6, 22⟩,
  ⟨164, 32, 8, 8, 24⟩,
  ⟨164, 36, 8, 8, 32⟩,
  ⟨164, 128, 8, 8, 24⟩,
  ⟨164, 132, 8, 8, 32⟩,
  ⟨164, 160, 4, 10, 32⟩,
  ⟨164, 164, 0, 10, 30⟩,
  ⟨165, 1, 8, 4, 30⟩,
  ⟨165, 4, 8, 4, 30⟩,
  ⟨165, 5, 6, 6, 44⟩,
  ⟨165, 32, 6, 8, 30⟩,
  ⟨165, 33, 6, 8, 44⟩,
  ⟨165, 36, 6, 8, 44⟩,
  ⟨165, 37, 6, 8, 46⟩,
  ⟨165, 128, 6, 8, 30⟩,
  ⟨165, 129, 6, 8, 44⟩,
  ⟨165, 132, 6, 8, 44⟩,
  ⟨165, 133, 6, 8, 46⟩,
  ⟨165, 160, 4, 8, 40⟩,
  ⟨165, 161, 2, 8, 44⟩,
  ⟨165, 164, 2, 8, 44⟩,
  ⟨165, 165, 0, 10, 40⟩]

theorem erdos1011PriceS8L5Range159Keys : erdos1011PriceS8L5Range159Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS8L5Range159Domain 159 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS8L5Range159Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 8 5 5) erdos1011PriceS8L5Limit erdos1011PriceS8L5Bad erdos1011PriceS8L5Range159Table = true := by
  decide +kernel

theorem erdos1011PriceS8L5Range159 {R J : Nat}
    (hR : 159 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 8 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 8 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS8L5Limit R ∨ (R,J) ∈ erdos1011PriceS8L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 256 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS8L5Range159Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS8L5Range159Keys erdos1011PriceS8L5Range159Check hR hJdom hsub

#print axioms erdos1011PriceS8L5Range159
