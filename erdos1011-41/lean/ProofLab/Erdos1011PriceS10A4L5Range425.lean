import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range425Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range425Table : List Erdos1011PriceWitness := [
  ⟨425, 1, 8, 6, 40⟩,
  ⟨425, 8, 8, 6, 40⟩,
  ⟨425, 9, 8, 8, 64⟩,
  ⟨425, 32, 8, 8, 40⟩,
  ⟨425, 33, 8, 8, 64⟩,
  ⟨425, 40, 8, 8, 64⟩,
  ⟨425, 41, 8, 8, 72⟩,
  ⟨425, 128, 8, 8, 40⟩,
  ⟨425, 129, 8, 8, 64⟩,
  ⟨425, 136, 8, 8, 64⟩,
  ⟨425, 137, 8, 8, 72⟩,
  ⟨425, 160, 8, 8, 64⟩,
  ⟨425, 161, 8, 8, 72⟩,
  ⟨425, 168, 8, 8, 72⟩,
  ⟨425, 169, 8, 8, 64⟩,
  ⟨425, 256, 8, 8, 40⟩,
  ⟨425, 257, 8, 8, 64⟩,
  ⟨425, 264, 8, 8, 64⟩,
  ⟨425, 265, 8, 8, 72⟩,
  ⟨425, 288, 8, 8, 64⟩,
  ⟨425, 289, 8, 8, 72⟩,
  ⟨425, 296, 8, 8, 72⟩,
  ⟨425, 297, 8, 8, 64⟩,
  ⟨425, 384, 8, 8, 64⟩,
  ⟨425, 385, 8, 8, 72⟩,
  ⟨425, 392, 8, 8, 72⟩,
  ⟨425, 393, 8, 8, 64⟩,
  ⟨425, 416, 6, 8, 64⟩,
  ⟨425, 417, 4, 8, 58⟩,
  ⟨425, 424, 4, 8, 58⟩,
  ⟨426, 2, 8, 6, 40⟩,
  ⟨426, 8, 8, 6, 40⟩,
  ⟨426, 10, 8, 8, 64⟩,
  ⟨426, 32, 8, 8, 40⟩,
  ⟨426, 34, 8, 8, 64⟩,
  ⟨426, 40, 8, 8, 64⟩,
  ⟨426, 42, 8, 8, 72⟩,
  ⟨426, 128, 8, 8, 40⟩,
  ⟨426, 130, 8, 8, 64⟩,
  ⟨426, 136, 8, 8, 64⟩,
  ⟨426, 138, 8, 8, 72⟩,
  ⟨426, 160, 8, 8, 64⟩,
  ⟨426, 162, 8, 8, 72⟩,
  ⟨426, 168, 8, 8, 72⟩,
  ⟨426, 170, 8, 8, 64⟩,
  ⟨426, 256, 8, 8, 40⟩,
  ⟨426, 258, 8, 8, 64⟩,
  ⟨426, 264, 8, 8, 64⟩,
  ⟨426, 266, 8, 8, 72⟩,
  ⟨426, 288, 8, 8, 64⟩,
  ⟨426, 290, 8, 8, 72⟩,
  ⟨426, 296, 8, 8, 72⟩,
  ⟨426, 298, 8, 8, 64⟩,
  ⟨426, 384, 8, 8, 64⟩,
  ⟨426, 386, 8, 8, 72⟩,
  ⟨426, 392, 8, 8, 72⟩,
  ⟨426, 394, 8, 8, 64⟩,
  ⟨426, 416, 6, 8, 64⟩,
  ⟨426, 418, 4, 8, 58⟩,
  ⟨426, 424, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range425Keys : erdos1011PriceS10A4L5Range425Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range425Domain 425 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range425Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range425Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range425 {R J : Nat}
    (hR : 425 ≤ R ∧ R < 427) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range425Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range425Keys erdos1011PriceS10A4L5Range425Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range425
