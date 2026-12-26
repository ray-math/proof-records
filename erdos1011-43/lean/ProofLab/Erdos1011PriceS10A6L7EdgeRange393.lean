import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange393Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange393Table : List Erdos1011PriceWitness := [
  ⟨393, 1, 10, 8, 38⟩,
  ⟨393, 8, 10, 8, 38⟩,
  ⟨393, 9, 8, 8, 56⟩,
  ⟨393, 128, 8, 10, 38⟩,
  ⟨393, 129, 8, 10, 56⟩,
  ⟨393, 136, 8, 10, 56⟩,
  ⟨393, 137, 8, 10, 58⟩,
  ⟨393, 256, 8, 10, 38⟩,
  ⟨393, 257, 8, 10, 56⟩,
  ⟨393, 264, 8, 10, 56⟩,
  ⟨393, 265, 8, 10, 58⟩,
  ⟨393, 384, 6, 10, 56⟩,
  ⟨393, 385, 6, 12, 58⟩,
  ⟨393, 392, 6, 12, 58⟩,
  ⟨393, 393, 0, 12, 48⟩,
  ⟨394, 2, 10, 6, 38⟩,
  ⟨394, 8, 10, 6, 38⟩,
  ⟨394, 10, 10, 8, 56⟩,
  ⟨394, 128, 8, 10, 40⟩,
  ⟨394, 130, 8, 10, 58⟩,
  ⟨394, 136, 8, 10, 58⟩,
  ⟨394, 138, 8, 10, 60⟩,
  ⟨394, 256, 8, 10, 40⟩,
  ⟨394, 258, 8, 10, 58⟩,
  ⟨394, 264, 8, 10, 58⟩,
  ⟨394, 266, 8, 10, 60⟩,
  ⟨394, 384, 6, 12, 52⟩,
  ⟨394, 386, 6, 12, 56⟩,
  ⟨394, 392, 6, 12, 56⟩,
  ⟨394, 394, 0, 12, 48⟩,
  ⟨395, 1, 8, 8, 44⟩,
  ⟨395, 2, 8, 6, 44⟩,
  ⟨395, 8, 8, 6, 42⟩,
  ⟨395, 9, 8, 8, 68⟩,
  ⟨395, 10, 8, 8, 68⟩,
  ⟨395, 128, 8, 8, 44⟩,
  ⟨395, 129, 8, 10, 70⟩,
  ⟨395, 130, 8, 8, 70⟩,
  ⟨395, 136, 8, 8, 68⟩,
  ⟨395, 137, 8, 10, 80⟩,
  ⟨395, 138, 8, 10, 80⟩,
  ⟨395, 256, 8, 8, 44⟩,
  ⟨395, 257, 8, 10, 70⟩,
  ⟨395, 258, 8, 8, 70⟩,
  ⟨395, 264, 8, 8, 68⟩,
  ⟨395, 265, 8, 10, 80⟩,
  ⟨395, 266, 8, 10, 80⟩,
  ⟨395, 384, 6, 10, 64⟩,
  ⟨395, 385, 6, 10, 74⟩,
  ⟨395, 386, 6, 10, 74⟩,
  ⟨395, 392, 6, 10, 74⟩,
  ⟨395, 393, 6, 10, 74⟩,
  ⟨395, 394, 6, 10, 76⟩,
  ⟨396, 4, 8, 8, 36⟩,
  ⟨396, 8, 8, 8, 36⟩,
  ⟨396, 128, 8, 8, 36⟩,
  ⟨396, 132, 8, 10, 54⟩,
  ⟨396, 136, 8, 10, 54⟩,
  ⟨396, 256, 8, 8, 36⟩,
  ⟨396, 260, 8, 10, 54⟩,
  ⟨396, 264, 8, 10, 54⟩,
  ⟨396, 384, 8, 10, 54⟩,
  ⟨396, 388, 6, 12, 60⟩,
  ⟨396, 392, 6, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange393Keys : erdos1011PriceS10A6L7EdgeRange393Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange393Domain 393 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange393Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange393Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange393 {R J : Nat}
    (hR : 393 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange393Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange393Keys erdos1011PriceS10A6L7EdgeRange393Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange393
