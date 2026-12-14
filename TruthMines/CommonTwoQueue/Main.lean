module

public import TruthMines.CommonTwoQueue.Pack
public import TruthMines.CommonTwoQueue.Transfer
public import TruthMines.CommonTwoQueue.Implementation

/-!
# An exact wait-free FIFO queue from registers and test-and-set

This is the unrestricted enqueue/dequeue problem posed in the
introduction of Attiya, Castañeda and Hendler, OPODIS 2015, paper 31,
and listed as TCS-3416. Every named process may perform either kind
of operation, any number of times.

The program below works with natural-number addresses, initially empty
finite binary strings in the register bank, and initially clear bits in
the test-and-set bank. Its inputs are a process-local invocation name,
a request, and the replies to its own earlier actions in this call.

See 'Correct' for the quantification over schedules, 'Execution.Linearizable'
and 'Queue.FIFO' for the ordinary linearizability specification, and
'Execution.WaitFree' for individual progress under arbitrary interference.
-/

@[expose] public section

namespace TruthMines.CommonTwoQueue

namespace Queue

def layout (n : ℕ) : Layout (Log.Address n) Log.Bit :=
  ⟨Log.location, Log.index, Log.location_injective, Log.index_injective⟩

/-- Executable next-action function on the two physical memory banks. -/
def binary (n : ℕ) : Driver n Raw RawReply :=
  Wire.compile (layout n) (implementation n)

theorem binary_correct {n : ℕ} (hn : 0 < n) :
    Correct RAM.hardware (binary n) :=
  Wire.correct (layout n) (implementation_correct hn)

end Queue

/-- For every finite process count at least two there is a deterministic
wait-free linearizable FIFO implementation from registers and test-and-set. -/
theorem waitFreeExactFIFO (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool), Correct RAM.hardware d :=
  ⟨Queue.binary n, Queue.binary_correct (by omega)⟩

end TruthMines.CommonTwoQueue
