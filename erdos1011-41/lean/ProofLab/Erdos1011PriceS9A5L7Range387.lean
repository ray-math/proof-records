import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range387Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range387Table : List Erdos1011PriceWitness := [
  ⟨387, 1, 6, 6, 28⟩,
  ⟨387, 2, 6, 6, 28⟩,
  ⟨387, 128, 6, 6, 28⟩,
  ⟨387, 129, 6, 8, 42⟩,
  ⟨387, 130, 6, 8, 42⟩,
  ⟨387, 256, 6, 6, 28⟩,
  ⟨387, 257, 6, 8, 42⟩,
  ⟨387, 258, 6, 8, 42⟩,
  ⟨387, 384, 6, 8, 42⟩,
  ⟨387, 385, 4, 10, 48⟩,
  ⟨387, 386, 4, 10, 48⟩,
  ⟨388, 4, 8, 6, 22⟩,
  ⟨388, 128, 8, 8, 24⟩,
  ⟨388, 132, 8, 8, 32⟩,
  ⟨388, 256, 8, 8, 24⟩,
  ⟨388, 260, 8, 8, 32⟩,
  ⟨388, 384, 6, 10, 32⟩,
  ⟨388, 388, 0, 10, 30⟩,
  ⟨389, 1, 8, 4, 30⟩,
  ⟨389, 4, 8, 4, 30⟩,
  ⟨389, 5, 8, 6, 44⟩,
  ⟨389, 128, 6, 8, 32⟩,
  ⟨389, 129, 6, 8, 46⟩,
  ⟨389, 132, 6, 8, 46⟩,
  ⟨389, 133, 6, 8, 48⟩,
  ⟨389, 256, 6, 8, 32⟩,
  ⟨389, 257, 6, 8, 46⟩,
  ⟨389, 260, 6, 8, 46⟩,
  ⟨389, 261, 6, 8, 48⟩,
  ⟨389, 384, 4, 10, 40⟩,
  ⟨389, 385, 4, 10, 44⟩,
  ⟨389, 388, 4, 10, 44⟩,
  ⟨389, 389, 0, 10, 40⟩,
  ⟨390, 2, 6, 6, 28⟩,
  ⟨390, 4, 6, 6, 28⟩,
  ⟨390, 128, 6, 6, 28⟩,
  ⟨390, 130, 6, 8, 42⟩,
  ⟨390, 132, 6, 8, 42⟩,
  ⟨390, 256, 6, 6, 28⟩,
  ⟨390, 258, 6, 8, 42⟩,
  ⟨390, 260, 6, 8, 42⟩,
  ⟨390, 384, 6, 8, 42⟩,
  ⟨390, 386, 4, 10, 48⟩,
  ⟨390, 388, 4, 10, 48⟩,
  ⟨391, 1, 6, 4, 30⟩,
  ⟨391, 2, 6, 6, 30⟩,
  ⟨391, 4, 6, 4, 30⟩,
  ⟨391, 5, 6, 6, 48⟩,
  ⟨391, 128, 6, 6, 30⟩,
  ⟨391, 129, 6, 6, 50⟩,
  ⟨391, 130, 4, 8, 50⟩,
  ⟨391, 132, 6, 6, 50⟩,
  ⟨391, 133, 4, 8, 60⟩,
  ⟨391, 256, 6, 6, 30⟩,
  ⟨391, 257, 6, 6, 50⟩,
  ⟨391, 258, 4, 8, 50⟩,
  ⟨391, 260, 6, 6, 50⟩,
  ⟨391, 261, 4, 8, 60⟩,
  ⟨391, 384, 4, 8, 50⟩,
  ⟨391, 385, 4, 8, 58⟩,
  ⟨391, 386, 4, 8, 58⟩,
  ⟨391, 388, 4, 8, 58⟩,
  ⟨391, 389, 4, 8, 62⟩,
  ⟨392, 8, 8, 6, 22⟩,
  ⟨392, 128, 8, 8, 24⟩,
  ⟨392, 136, 8, 8, 32⟩,
  ⟨392, 256, 8, 8, 24⟩,
  ⟨392, 264, 8, 8, 32⟩,
  ⟨392, 384, 6, 10, 32⟩,
  ⟨392, 392, 0, 10, 30⟩]

theorem erdos1011PriceS9A5L7Range387Keys : erdos1011PriceS9A5L7Range387Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range387Domain 387 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range387Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range387Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range387 {R J : Nat}
    (hR : 387 ≤ R ∧ R < 393) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range387Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range387Keys erdos1011PriceS9A5L7Range387Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range387
