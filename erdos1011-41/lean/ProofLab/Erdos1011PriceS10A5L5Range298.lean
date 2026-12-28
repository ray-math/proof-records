import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range298Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range298Table : List Erdos1011PriceWitness := [
  ⟨298, 2, 10, 8, 40⟩,
  ⟨298, 8, 10, 8, 40⟩,
  ⟨298, 10, 10, 10, 60⟩,
  ⟨298, 32, 10, 10, 40⟩,
  ⟨298, 34, 10, 10, 60⟩,
  ⟨298, 40, 10, 10, 60⟩,
  ⟨298, 42, 10, 10, 60⟩,
  ⟨298, 256, 10, 10, 40⟩,
  ⟨298, 258, 10, 10, 60⟩,
  ⟨298, 264, 10, 10, 60⟩,
  ⟨298, 266, 10, 10, 60⟩,
  ⟨298, 288, 8, 10, 56⟩,
  ⟨298, 290, 8, 10, 56⟩,
  ⟨298, 296, 8, 10, 56⟩,
  ⟨298, 298, 0, 10, 40⟩,
  ⟨299, 1, 10, 8, 50⟩,
  ⟨299, 2, 10, 8, 50⟩,
  ⟨299, 8, 10, 6, 48⟩,
  ⟨299, 9, 10, 8, 80⟩,
  ⟨299, 10, 10, 8, 80⟩,
  ⟨299, 32, 10, 10, 50⟩,
  ⟨299, 33, 8, 10, 80⟩,
  ⟨299, 34, 8, 10, 80⟩,
  ⟨299, 40, 10, 10, 80⟩,
  ⟨299, 41, 8, 10, 90⟩,
  ⟨299, 42, 8, 10, 90⟩,
  ⟨299, 256, 10, 10, 50⟩,
  ⟨299, 257, 8, 10, 80⟩,
  ⟨299, 258, 8, 10, 80⟩,
  ⟨299, 264, 10, 10, 80⟩,
  ⟨299, 265, 8, 10, 90⟩,
  ⟨299, 266, 8, 10, 90⟩,
  ⟨299, 288, 8, 10, 72⟩,
  ⟨299, 289, 6, 10, 80⟩,
  ⟨299, 290, 6, 10, 80⟩,
  ⟨299, 296, 8, 10, 82⟩,
  ⟨299, 297, 8, 10, 74⟩,
  ⟨299, 298, 8, 10, 74⟩,
  ⟨300, 4, 10, 10, 40⟩,
  ⟨300, 8, 10, 10, 40⟩,
  ⟨300, 32, 10, 10, 40⟩,
  ⟨300, 36, 10, 10, 60⟩,
  ⟨300, 40, 10, 10, 60⟩,
  ⟨300, 256, 10, 10, 40⟩,
  ⟨300, 260, 10, 10, 60⟩,
  ⟨300, 264, 10, 10, 60⟩,
  ⟨300, 288, 8, 10, 60⟩,
  ⟨300, 292, 8, 10, 58⟩,
  ⟨300, 296, 8, 10, 58⟩,
  ⟨301, 1, 10, 6, 48⟩,
  ⟨301, 4, 10, 8, 50⟩,
  ⟨301, 5, 10, 8, 80⟩,
  ⟨301, 8, 10, 8, 50⟩,
  ⟨301, 9, 10, 8, 80⟩,
  ⟨301, 32, 10, 10, 50⟩,
  ⟨301, 33, 10, 10, 80⟩,
  ⟨301, 36, 8, 10, 80⟩,
  ⟨301, 37, 8, 10, 90⟩,
  ⟨301, 40, 8, 10, 80⟩,
  ⟨301, 41, 8, 10, 90⟩,
  ⟨301, 256, 10, 10, 50⟩,
  ⟨301, 257, 10, 10, 80⟩,
  ⟨301, 260, 8, 10, 80⟩,
  ⟨301, 261, 8, 10, 90⟩,
  ⟨301, 264, 8, 10, 80⟩,
  ⟨301, 265, 8, 10, 90⟩,
  ⟨301, 288, 8, 10, 72⟩,
  ⟨301, 289, 8, 10, 82⟩,
  ⟨301, 292, 6, 10, 80⟩,
  ⟨301, 293, 8, 10, 74⟩,
  ⟨301, 296, 6, 10, 80⟩,
  ⟨301, 297, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range298Keys : erdos1011PriceS10A5L5Range298Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range298Domain 298 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range298Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range298Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range298 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 302) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range298Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range298Keys erdos1011PriceS10A5L5Range298Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range298
