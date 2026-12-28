import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range117Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 8, 6, 40⟩,
  ⟨117, 4, 8, 4, 38⟩,
  ⟨117, 5, 8, 6, 64⟩,
  ⟨117, 16, 8, 6, 40⟩,
  ⟨117, 20, 8, 6, 64⟩,
  ⟨117, 32, 8, 8, 40⟩,
  ⟨117, 33, 6, 8, 62⟩,
  ⟨117, 36, 6, 8, 64⟩,
  ⟨117, 37, 6, 8, 70⟩,
  ⟨117, 48, 6, 8, 62⟩,
  ⟨117, 52, 6, 8, 70⟩,
  ⟨117, 64, 8, 8, 40⟩,
  ⟨117, 65, 6, 8, 62⟩,
  ⟨117, 68, 6, 8, 64⟩,
  ⟨117, 69, 6, 8, 70⟩,
  ⟨117, 80, 6, 8, 62⟩,
  ⟨117, 84, 6, 8, 70⟩,
  ⟨117, 96, 6, 8, 56⟩,
  ⟨117, 97, 4, 8, 60⟩,
  ⟨117, 100, 6, 8, 64⟩,
  ⟨117, 101, 4, 8, 58⟩,
  ⟨117, 112, 4, 8, 60⟩,
  ⟨117, 116, 4, 8, 58⟩,
  ⟨118, 2, 8, 6, 40⟩,
  ⟨118, 4, 8, 6, 40⟩,
  ⟨118, 16, 8, 4, 38⟩,
  ⟨118, 18, 8, 6, 64⟩,
  ⟨118, 20, 8, 6, 64⟩,
  ⟨118, 32, 8, 8, 40⟩,
  ⟨118, 34, 6, 8, 62⟩,
  ⟨118, 36, 6, 8, 62⟩,
  ⟨118, 48, 6, 8, 64⟩,
  ⟨118, 50, 6, 8, 70⟩,
  ⟨118, 52, 6, 8, 70⟩,
  ⟨118, 64, 8, 8, 40⟩,
  ⟨118, 66, 6, 8, 62⟩,
  ⟨118, 68, 6, 8, 62⟩,
  ⟨118, 80, 6, 8, 64⟩,
  ⟨118, 82, 6, 8, 70⟩,
  ⟨118, 84, 6, 8, 70⟩,
  ⟨118, 96, 6, 8, 56⟩,
  ⟨118, 98, 4, 8, 60⟩,
  ⟨118, 100, 4, 8, 60⟩,
  ⟨118, 112, 6, 8, 64⟩,
  ⟨118, 114, 4, 8, 58⟩,
  ⟨118, 116, 4, 8, 58⟩,
  ⟨119, 1, 6, 6, 44⟩,
  ⟨119, 2, 6, 6, 44⟩,
  ⟨119, 4, 6, 4, 44⟩,
  ⟨119, 5, 6, 6, 70⟩,
  ⟨119, 16, 6, 4, 44⟩,
  ⟨119, 18, 6, 6, 70⟩,
  ⟨119, 20, 6, 6, 70⟩,
  ⟨119, 32, 6, 6, 44⟩,
  ⟨119, 33, 6, 8, 68⟩,
  ⟨119, 34, 6, 8, 68⟩,
  ⟨119, 36, 6, 6, 70⟩,
  ⟨119, 37, 4, 8, 82⟩,
  ⟨119, 48, 6, 6, 70⟩,
  ⟨119, 50, 4, 8, 82⟩,
  ⟨119, 52, 6, 8, 84⟩,
  ⟨119, 64, 6, 6, 44⟩,
  ⟨119, 65, 6, 8, 68⟩,
  ⟨119, 66, 6, 8, 68⟩,
  ⟨119, 68, 6, 6, 70⟩,
  ⟨119, 69, 4, 8, 82⟩,
  ⟨119, 80, 6, 6, 70⟩,
  ⟨119, 82, 4, 8, 82⟩,
  ⟨119, 84, 6, 8, 84⟩,
  ⟨119, 96, 6, 8, 68⟩,
  ⟨119, 97, 4, 8, 74⟩,
  ⟨119, 98, 4, 8, 74⟩,
  ⟨119, 100, 4, 8, 82⟩,
  ⟨119, 101, 4, 8, 76⟩,
  ⟨119, 112, 4, 8, 82⟩,
  ⟨119, 114, 4, 8, 76⟩,
  ⟨119, 116, 4, 8, 84⟩]

theorem erdos1011PriceS9A4L5Range117Keys : erdos1011PriceS9A4L5Range117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range117Domain 117 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range117Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range117Keys erdos1011PriceS9A4L5Range117Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range117
