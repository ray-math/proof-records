import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange785Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange785Table : List Erdos1011PriceWitness := [
  ⟨785, 1, 10, 8, 38⟩,
  ⟨785, 16, 10, 8, 38⟩,
  ⟨785, 17, 8, 8, 56⟩,
  ⟨785, 256, 8, 10, 38⟩,
  ⟨785, 257, 8, 10, 56⟩,
  ⟨785, 272, 8, 10, 56⟩,
  ⟨785, 273, 8, 10, 58⟩,
  ⟨785, 512, 8, 10, 38⟩,
  ⟨785, 513, 8, 10, 56⟩,
  ⟨785, 528, 8, 10, 56⟩,
  ⟨785, 529, 8, 10, 58⟩,
  ⟨785, 768, 6, 10, 56⟩,
  ⟨785, 769, 6, 12, 58⟩,
  ⟨785, 784, 6, 12, 58⟩,
  ⟨785, 785, 0, 12, 48⟩,
  ⟨786, 2, 10, 8, 38⟩,
  ⟨786, 16, 10, 8, 38⟩,
  ⟨786, 18, 8, 8, 56⟩,
  ⟨786, 256, 8, 10, 38⟩,
  ⟨786, 258, 8, 10, 56⟩,
  ⟨786, 272, 8, 10, 56⟩,
  ⟨786, 274, 8, 10, 58⟩,
  ⟨786, 512, 8, 10, 38⟩,
  ⟨786, 514, 8, 10, 56⟩,
  ⟨786, 528, 8, 10, 56⟩,
  ⟨786, 530, 8, 10, 58⟩,
  ⟨786, 768, 6, 10, 56⟩,
  ⟨786, 770, 6, 12, 58⟩,
  ⟨786, 784, 6, 12, 58⟩,
  ⟨786, 786, 0, 12, 48⟩,
  ⟨787, 1, 8, 8, 40⟩,
  ⟨787, 2, 8, 8, 40⟩,
  ⟨787, 16, 8, 6, 40⟩,
  ⟨787, 17, 8, 8, 64⟩,
  ⟨787, 18, 8, 8, 64⟩,
  ⟨787, 256, 8, 8, 40⟩,
  ⟨787, 257, 8, 8, 68⟩,
  ⟨787, 258, 8, 8, 68⟩,
  ⟨787, 272, 8, 8, 66⟩,
  ⟨787, 273, 6, 10, 78⟩,
  ⟨787, 274, 6, 10, 78⟩,
  ⟨787, 512, 8, 8, 40⟩,
  ⟨787, 513, 8, 8, 68⟩,
  ⟨787, 514, 8, 8, 68⟩,
  ⟨787, 528, 8, 8, 66⟩,
  ⟨787, 529, 6, 10, 78⟩,
  ⟨787, 530, 6, 10, 78⟩,
  ⟨787, 768, 6, 10, 66⟩,
  ⟨787, 769, 6, 10, 76⟩,
  ⟨787, 770, 6, 10, 76⟩,
  ⟨787, 784, 6, 10, 76⟩,
  ⟨787, 785, 6, 10, 76⟩,
  ⟨787, 786, 6, 10, 76⟩,
  ⟨788, 4, 10, 6, 38⟩,
  ⟨788, 16, 10, 6, 38⟩,
  ⟨788, 20, 10, 8, 56⟩,
  ⟨788, 256, 8, 10, 40⟩,
  ⟨788, 260, 8, 10, 58⟩,
  ⟨788, 272, 8, 10, 58⟩,
  ⟨788, 276, 8, 10, 60⟩,
  ⟨788, 512, 8, 10, 40⟩,
  ⟨788, 516, 8, 10, 58⟩,
  ⟨788, 528, 8, 10, 58⟩,
  ⟨788, 532, 8, 10, 60⟩,
  ⟨788, 768, 6, 12, 52⟩,
  ⟨788, 772, 6, 12, 56⟩,
  ⟨788, 784, 6, 12, 56⟩,
  ⟨788, 788, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange785Keys : erdos1011PriceS10A6L7EdgeRange785Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange785Domain 785 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange785Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange785Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange785 {R J : Nat}
    (hR : 785 ≤ R ∧ R < 789) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange785Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange785Keys erdos1011PriceS10A6L7EdgeRange785Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange785
