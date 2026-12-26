import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange649Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange649Table : List Erdos1011PriceWitness := [
  ⟨649, 1, 10, 8, 38⟩,
  ⟨649, 8, 10, 8, 38⟩,
  ⟨649, 9, 8, 8, 56⟩,
  ⟨649, 128, 8, 10, 38⟩,
  ⟨649, 129, 8, 10, 56⟩,
  ⟨649, 136, 8, 10, 56⟩,
  ⟨649, 137, 8, 10, 58⟩,
  ⟨649, 512, 8, 10, 38⟩,
  ⟨649, 513, 8, 10, 56⟩,
  ⟨649, 520, 8, 10, 56⟩,
  ⟨649, 521, 8, 10, 58⟩,
  ⟨649, 640, 6, 10, 56⟩,
  ⟨649, 641, 6, 12, 58⟩,
  ⟨649, 648, 6, 12, 58⟩,
  ⟨649, 649, 0, 12, 48⟩,
  ⟨650, 2, 10, 6, 38⟩,
  ⟨650, 8, 10, 6, 38⟩,
  ⟨650, 10, 10, 8, 56⟩,
  ⟨650, 128, 8, 10, 40⟩,
  ⟨650, 130, 8, 10, 58⟩,
  ⟨650, 136, 8, 10, 58⟩,
  ⟨650, 138, 8, 10, 60⟩,
  ⟨650, 512, 8, 10, 40⟩,
  ⟨650, 514, 8, 10, 58⟩,
  ⟨650, 520, 8, 10, 58⟩,
  ⟨650, 522, 8, 10, 60⟩,
  ⟨650, 640, 6, 12, 52⟩,
  ⟨650, 642, 6, 12, 56⟩,
  ⟨650, 648, 6, 12, 56⟩,
  ⟨650, 650, 0, 12, 48⟩,
  ⟨651, 1, 8, 8, 44⟩,
  ⟨651, 2, 8, 6, 44⟩,
  ⟨651, 8, 8, 6, 42⟩,
  ⟨651, 9, 8, 8, 68⟩,
  ⟨651, 10, 8, 8, 68⟩,
  ⟨651, 128, 8, 8, 44⟩,
  ⟨651, 129, 8, 10, 70⟩,
  ⟨651, 130, 8, 8, 70⟩,
  ⟨651, 136, 8, 8, 68⟩,
  ⟨651, 137, 8, 10, 80⟩,
  ⟨651, 138, 8, 10, 80⟩,
  ⟨651, 512, 8, 8, 44⟩,
  ⟨651, 513, 8, 10, 70⟩,
  ⟨651, 514, 8, 8, 70⟩,
  ⟨651, 520, 8, 8, 68⟩,
  ⟨651, 521, 8, 10, 80⟩,
  ⟨651, 522, 8, 10, 80⟩,
  ⟨651, 640, 6, 10, 64⟩,
  ⟨651, 641, 6, 10, 74⟩,
  ⟨651, 642, 6, 10, 74⟩,
  ⟨651, 648, 6, 10, 74⟩,
  ⟨651, 649, 6, 10, 74⟩,
  ⟨651, 650, 6, 10, 76⟩,
  ⟨652, 4, 8, 8, 36⟩,
  ⟨652, 8, 8, 8, 36⟩,
  ⟨652, 128, 8, 8, 36⟩,
  ⟨652, 132, 8, 10, 54⟩,
  ⟨652, 136, 8, 10, 54⟩,
  ⟨652, 512, 8, 8, 36⟩,
  ⟨652, 516, 8, 10, 54⟩,
  ⟨652, 520, 8, 10, 54⟩,
  ⟨652, 640, 8, 10, 54⟩,
  ⟨652, 644, 6, 12, 60⟩,
  ⟨652, 648, 6, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange649Keys : erdos1011PriceS10A6L7EdgeRange649Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange649Domain 649 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange649Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange649Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange649 {R J : Nat}
    (hR : 649 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange649Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange649Keys erdos1011PriceS10A6L7EdgeRange649Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange649
