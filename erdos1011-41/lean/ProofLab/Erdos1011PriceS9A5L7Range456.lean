import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range456Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range456Table : List Erdos1011PriceWitness := [
  ⟨456, 8, 8, 6, 30⟩,
  ⟨456, 64, 8, 6, 30⟩,
  ⟨456, 72, 6, 6, 44⟩,
  ⟨456, 128, 6, 8, 30⟩,
  ⟨456, 136, 6, 8, 44⟩,
  ⟨456, 192, 6, 8, 44⟩,
  ⟨456, 200, 6, 8, 46⟩,
  ⟨456, 256, 6, 8, 30⟩,
  ⟨456, 264, 6, 8, 44⟩,
  ⟨456, 320, 6, 8, 44⟩,
  ⟨456, 328, 6, 8, 46⟩,
  ⟨456, 384, 4, 8, 44⟩,
  ⟨456, 392, 4, 10, 46⟩,
  ⟨456, 448, 4, 10, 46⟩,
  ⟨456, 456, 0, 10, 40⟩,
  ⟨457, 1, 6, 6, 30⟩,
  ⟨457, 8, 6, 4, 30⟩,
  ⟨457, 9, 6, 6, 48⟩,
  ⟨457, 64, 6, 6, 30⟩,
  ⟨457, 72, 6, 6, 48⟩,
  ⟨457, 128, 6, 6, 30⟩,
  ⟨457, 129, 6, 6, 52⟩,
  ⟨457, 136, 6, 6, 50⟩,
  ⟨457, 137, 4, 8, 60⟩,
  ⟨457, 192, 6, 6, 52⟩,
  ⟨457, 200, 4, 8, 60⟩,
  ⟨457, 256, 6, 6, 30⟩,
  ⟨457, 257, 6, 6, 52⟩,
  ⟨457, 264, 6, 6, 50⟩,
  ⟨457, 265, 4, 8, 60⟩,
  ⟨457, 320, 6, 6, 52⟩,
  ⟨457, 328, 4, 8, 60⟩,
  ⟨457, 384, 4, 8, 50⟩,
  ⟨457, 385, 4, 8, 58⟩,
  ⟨457, 392, 4, 8, 58⟩,
  ⟨457, 393, 4, 8, 60⟩,
  ⟨457, 448, 4, 8, 58⟩,
  ⟨457, 456, 4, 8, 60⟩,
  ⟨458, 2, 6, 4, 36⟩,
  ⟨458, 8, 6, 4, 38⟩,
  ⟨458, 10, 6, 4, 56⟩,
  ⟨458, 64, 6, 4, 38⟩,
  ⟨458, 66, 6, 4, 56⟩,
  ⟨458, 72, 6, 4, 56⟩,
  ⟨458, 74, 6, 6, 62⟩,
  ⟨458, 128, 6, 8, 36⟩,
  ⟨458, 130, 6, 6, 56⟩,
  ⟨458, 136, 6, 8, 56⟩,
  ⟨458, 138, 6, 8, 64⟩,
  ⟨458, 192, 6, 8, 56⟩,
  ⟨458, 194, 6, 8, 64⟩,
  ⟨458, 200, 6, 8, 64⟩,
  ⟨458, 202, 6, 8, 60⟩,
  ⟨458, 256, 6, 8, 36⟩,
  ⟨458, 258, 6, 6, 56⟩,
  ⟨458, 264, 6, 8, 56⟩,
  ⟨458, 266, 6, 8, 64⟩,
  ⟨458, 320, 6, 8, 56⟩,
  ⟨458, 322, 6, 8, 64⟩,
  ⟨458, 328, 6, 8, 64⟩,
  ⟨458, 330, 6, 8, 60⟩,
  ⟨458, 384, 4, 8, 48⟩,
  ⟨458, 386, 2, 8, 56⟩,
  ⟨458, 392, 3, 8, 55⟩,
  ⟨458, 394, 0, 10, 56⟩,
  ⟨458, 448, 3, 8, 55⟩,
  ⟨458, 450, 0, 10, 56⟩,
  ⟨458, 456, 0, 10, 50⟩,
  ⟨458, 458, 0, 10, 50⟩]

theorem erdos1011PriceS9A5L7Range456Keys : erdos1011PriceS9A5L7Range456Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range456Domain 456 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range456Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range456Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range456 {R J : Nat}
    (hR : 456 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range456Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range456Keys erdos1011PriceS9A5L7Range456Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range456
