import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range421Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range421Table : List Erdos1011PriceWitness := [
  ⟨421, 1, 6, 4, 36⟩,
  ⟨421, 4, 6, 4, 38⟩,
  ⟨421, 5, 6, 4, 56⟩,
  ⟨421, 32, 6, 4, 38⟩,
  ⟨421, 33, 6, 4, 56⟩,
  ⟨421, 36, 6, 4, 56⟩,
  ⟨421, 37, 6, 6, 62⟩,
  ⟨421, 128, 6, 8, 36⟩,
  ⟨421, 129, 6, 6, 56⟩,
  ⟨421, 132, 6, 8, 56⟩,
  ⟨421, 133, 6, 8, 64⟩,
  ⟨421, 160, 6, 8, 56⟩,
  ⟨421, 161, 6, 8, 64⟩,
  ⟨421, 164, 6, 8, 64⟩,
  ⟨421, 165, 6, 8, 60⟩,
  ⟨421, 256, 6, 8, 36⟩,
  ⟨421, 257, 6, 6, 56⟩,
  ⟨421, 260, 6, 8, 56⟩,
  ⟨421, 261, 6, 8, 64⟩,
  ⟨421, 288, 6, 8, 56⟩,
  ⟨421, 289, 6, 8, 64⟩,
  ⟨421, 292, 6, 8, 64⟩,
  ⟨421, 293, 6, 8, 60⟩,
  ⟨421, 384, 4, 8, 48⟩,
  ⟨421, 385, 2, 8, 56⟩,
  ⟨421, 388, 3, 8, 55⟩,
  ⟨421, 389, 0, 10, 56⟩,
  ⟨421, 416, 3, 8, 55⟩,
  ⟨421, 417, 0, 10, 56⟩,
  ⟨421, 420, 0, 10, 50⟩,
  ⟨421, 421, 0, 10, 50⟩,
  ⟨422, 2, 6, 6, 30⟩,
  ⟨422, 4, 6, 6, 30⟩,
  ⟨422, 32, 6, 4, 30⟩,
  ⟨422, 34, 6, 6, 48⟩,
  ⟨422, 36, 6, 6, 48⟩,
  ⟨422, 128, 6, 6, 30⟩,
  ⟨422, 130, 6, 6, 52⟩,
  ⟨422, 132, 6, 6, 52⟩,
  ⟨422, 160, 6, 6, 50⟩,
  ⟨422, 162, 4, 8, 60⟩,
  ⟨422, 164, 4, 8, 60⟩,
  ⟨422, 256, 6, 6, 30⟩,
  ⟨422, 258, 6, 6, 52⟩,
  ⟨422, 260, 6, 6, 52⟩,
  ⟨422, 288, 6, 6, 50⟩,
  ⟨422, 290, 4, 8, 60⟩,
  ⟨422, 292, 4, 8, 60⟩,
  ⟨422, 384, 4, 8, 50⟩,
  ⟨422, 386, 4, 8, 58⟩,
  ⟨422, 388, 4, 8, 58⟩,
  ⟨422, 416, 4, 8, 58⟩,
  ⟨422, 418, 4, 8, 60⟩,
  ⟨422, 420, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range421Keys : erdos1011PriceS9A5L7Range421Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range421Domain 421 2 := by decide +kernel

theorem erdos1011PriceS9A5L7Range421Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range421Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range421 {R J : Nat}
    (hR : 421 ≤ R ∧ R < 423) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range421Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range421Keys erdos1011PriceS9A5L7Range421Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range421
